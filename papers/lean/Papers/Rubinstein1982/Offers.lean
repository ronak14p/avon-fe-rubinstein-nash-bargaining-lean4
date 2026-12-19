import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Histories record rejected responder shares, most recent first. True denotes
the first player. A responder may accept, exit to a floor, or counter next period. -/
noncomputable section
namespace Papers.Rubinstein1982
abbrev Share := Set.Icc (0 : ℝ) 1
abbrev Hist := List Share

structure Game where
  d : Bool → ℝ
  floor : Bool → ℝ
  pos : ∀ i, 0 < d i
  lt : ∀ i, d i < 1
  nonneg : ∀ i, 0 ≤ floor i
  small : ∀ i, floor i < 1

inductive Move | take | quit | wait
open Move

structure Profile where
  offer : Bool → Hist → Share
  reply : Bool → Hist → Share → Move
  p : Bool → Hist → ℝ
  r : Bool → Hist → ℝ

variable (g : Game) (s : Profile)
def prop (i : Bool) (h : Hist) (z : Share) : Move → ℝ
  | take => 1-z.val
  | quit => 0
  | wait => g.d i * s.r (!i) (z::h)

def resp (i : Bool) (h : Hist) (z : Share) : Move → ℝ
  | take => z.val
  | quit => g.floor (!i)
  | wait => g.d (!i) * s.p (!i) (z::h)

/-- Bounded continuation values, consistency and optimality at both decision nodes. -/
structure SPE : Prop where
  pn : ∀ i h, 0 ≤ s.p i h
  rn : ∀ i h, 0 ≤ s.r i h
  resource : ∀ i h, s.p i h + s.r i h ≤ 1
  pc : ∀ i h, s.p i h = prop g s i h (s.offer i h) (s.reply i h (s.offer i h))
  rc : ∀ i h, s.r i h = resp g s i h (s.offer i h) (s.reply i h (s.offer i h))
  bestP : ∀ i h z, prop g s i h z (s.reply i h z) ≤ s.p i h
  bestR : ∀ i h z m, resp g s i h z m ≤ resp g s i h z (s.reply i h z)

/-- Payoffs attainable by a unilateral strategy change. The flag says whether the
deviator currently proposes. Zero includes endless delay, even as an upper test. -/
inductive Deviation : Bool → Bool → Hist → ℝ → Prop
  | zero (b i h) : Deviation b i h 0
  | takeP {i h z} : s.reply i h z = take → Deviation true i h (1-z.val)
  | quitR {i h} : Deviation false i h (g.floor (!i))
  | takeR {i h} : Deviation false i h (s.offer i h).val
  | waitP {i h z v} : s.reply i h z = wait → Deviation false (!i) (z::h) v →
      Deviation true i h (g.d i*v)
  | waitR {i h v} : Deviation true (!i) (s.offer i h::h) v →
      Deviation false i h (g.d (!i)*v)

variable {g s}
theorem noDeviation (e : SPE g s) {b i : Bool} {h : Hist} {v : ℝ}
    (dv : Deviation g s b i h v) : v ≤ if b then s.p i h else s.r i h := by
  induction dv with
  | zero b i h => cases b; exact e.rn i h; exact e.pn i h
  | @takeP i h z eq => simpa [eq,prop] using e.bestP i h z
  | @quitR i h => rw [e.rc]; exact e.bestR i h _ quit
  | @takeR i h => rw [e.rc]; exact e.bestR i h _ take
  | @waitP i h z v eq _ ih =>
    have m := e.bestP i h z
    rw [eq] at m
    exact (mul_le_mul_of_nonneg_left ih (g.pos i).le).trans m
  | @waitR i h v _ ih =>
    rw [e.rc]
    exact (mul_le_mul_of_nonneg_left ih (g.pos (!i)).le).trans (e.bestR i h _ wait)

def step (g : Game) (i : Bool) (v : ℝ) := 1 - max (g.floor (!i)) (g.d (!i)*v)

def high (s : Profile) (i : Bool) := ⨆ h, s.p i h
def low (s : Profile) (i : Bool) := ⨅ h, s.p i h

theorem pUpper (e : SPE g s) (i : Bool) (h : Hist) : s.p i h ≤ 1 := by
  linarith [e.resource i h,e.rn i h]

theorem extremes (e : SPE g s) (i : Bool) (h : Hist) :
    low s i ≤ s.p i h ∧ s.p i h ≤ high s i := by
  exact ⟨ciInf_le (show BddBelow (Set.range (s.p i)) from
    ⟨0,by rintro _ ⟨k,rfl⟩; exact e.pn i k⟩) h,
    le_ciSup (show BddAbove (Set.range (s.p i)) from
    ⟨1,by rintro _ ⟨k,rfl⟩; exact pUpper e i k⟩) h⟩

theorem reservation (e : SPE g s) (i : Bool) (h : Hist) :
    max (g.floor (!i)) (g.d (!i)*low s (!i)) ≤ s.r i h := by
  rw [e.rc]
  exact max_le (e.bestR i h _ quit)
    ((mul_le_mul_of_nonneg_left (extremes e (!i) (s.offer i h::h)).1
      (g.pos (!i)).le).trans (e.bestR i h _ wait))

theorem sandwich (e : SPE g s) (i : Bool) :
    step g i (high s (!i)) ≤ low s i ∧ high s i ≤ step g i (low s (!i)) := by
  constructor
  · apply le_ciInf
    intro h
    let k := max (g.floor (!i)) (g.d (!i)*high s (!i))
    change 1-k ≤ s.p i h
    by_contra! bad
    have kn : 0 ≤ k := (g.nonneg _).trans (le_max_left _ _)
    let z : Share := ⟨(k+1-s.p i h)/2, by constructor <;> linarith [e.pn i h]⟩
    have strict : k < z.val := by dsimp [z]; linarith
    have t : s.reply i h z = take := by
      have m := e.bestR i h z take
      change z.val ≤ _ at m
      cases eq : s.reply i h z with
      | take => rfl
      | quit =>
        rw [eq] at m
        exact False.elim (strict.not_ge (m.trans (le_max_left _ _)))
      | wait =>
        rw [eq] at m
        exact False.elim (strict.not_ge (m.trans ((mul_le_mul_of_nonneg_left
          (extremes e (!i) (z::h)).2 (g.pos (!i)).le).trans (le_max_right _ _))))
    have m := e.bestP i h z
    rw [t] at m
    change 1-(k+1-s.p i h)/2 ≤ s.p i h at m
    linarith
  · apply ciSup_le
    intro h
    unfold step
    linarith [e.resource i h,reservation e i h]

theorem spread (e : SPE g s) (i : Bool) :
    high s i - low s i ≤ g.d (!i)*(high s (!i)-low s (!i)) := by
  obtain ⟨l,u⟩ := sandwich e i
  unfold step at l u
  obtain ⟨a,b⟩ := extremes e (!i) []
  have m := mul_le_mul_of_nonneg_left (a.trans b) (g.pos (!i)).le
  rcases le_total (g.floor (!i)) (g.d (!i)*high s (!i)) with c|c
  · rw [max_eq_right c] at l
    linarith [le_max_right (g.floor (!i)) (g.d (!i)*low s (!i))]
  · rw [max_eq_left c] at l
    linarith [le_max_left (g.floor (!i)) (g.d (!i)*low s (!i))]

theorem collapse (e : SPE g s) (i : Bool) : high s i = low s i := by
  obtain ⟨l,u⟩ := extremes e i []
  have m := spread e (!i)
  simp only [Bool.not_not] at m
  have t := (spread e i).trans (mul_le_mul_of_nonneg_left m (g.pos (!i)).le)
  have c := mul_lt_one_of_nonneg_of_lt_one_left (g.pos (!i)).le (g.lt (!i)) (g.lt i).le
  by_contra ne
  have pos := sub_pos.mpr (lt_of_le_of_ne (l.trans u) (Ne.symm ne))
  nlinarith only [t,mul_pos (sub_pos.mpr c) pos]

theorem fixed (e : SPE g s) (i : Bool) :
    high s i = step g i (high s (!i)) := by
  have h := sandwich e i
  rw [← collapse e i, ← collapse e (!i)] at h
  exact le_antisymm h.2 h.1

theorem immediate (e : SPE g s) (i : Bool) (h : Hist) :
    s.p i h = high s i ∧ s.r i h = 1-high s i ∧
    s.reply i h (s.offer i h) = take ∧ (s.offer i h).val = 1-high s i := by
  have bounds := extremes e i h
  rw [← collapse e i] at bounds
  have ep := le_antisymm bounds.2 bounds.1
  have m := reservation e i h
  rw [← collapse e (!i)] at m
  have f := fixed e i
  unfold step at f
  have er : s.r i h = 1-high s i := by linarith [e.resource i h]
  have t : s.reply i h (s.offer i h) = take := by
    have p := e.pc i h
    have r := e.rc i h
    cases eq : s.reply i h (s.offer i h) with
    | take => rfl
    | quit =>
      rw [eq] at p r
      simp only [prop,resp] at p r
      linarith [g.small (!i)]
    | wait =>
      rw [eq] at p r
      simp only [prop,resp] at p r
      let k := s.offer i h :: h
      let d := max (g.d i) (g.d (!i))
      have lt : d < 1 := max_lt (g.lt _) (g.lt _)
      have hn : 0 ≤ d := (g.pos i).le.trans (le_max_left _ _)
      have a := mul_le_mul_of_nonneg_right (show g.d i ≤ d from le_max_left _ _) (e.rn (!i) k)
      have b := mul_le_mul_of_nonneg_right (show g.d (!i) ≤ d from le_max_right _ _) (e.pn (!i) k)
      have c := mul_le_mul_of_nonneg_left (e.resource (!i) k) hn
      dsimp [k] at a b c
      linarith
  refine ⟨ep,er,t,?_⟩
  have r := e.rc i h
  rw [t] at r
  exact r.symm.trans er

def share (a b : ℝ) := (1-b)/(1-a*b)

theorem denominator {a b : ℝ} (ap : 0 < a) (al : a < 1) (bl : b < 1) :
    0 < 1-a*b := sub_pos.mpr (mul_lt_one_of_nonneg_of_lt_one_left ap.le al bl.le)

theorem shareFacts {a b : ℝ} (ap : 0 < a) (al : a < 1) (bp : 0 < b) (bl : b < 1) :
    0 < share a b ∧ share a b < 1 ∧ share a b = 1-b*(1-a*share a b) := by
  have d := denominator ap al bl
  unfold share
  refine ⟨div_pos (by linarith) d,(div_lt_one d).2 (by nlinarith),?_⟩
  linarith only [div_mul_cancel₀ (1-b) d.ne']

/-- Only the second player has a positive exit payoff. -/
def solution (g : Game) := min (1-g.floor false) (share (g.d true) (g.d false))

theorem rubinstein (e : SPE g s) (zero : g.floor true = 0) :
    high s true = solution g ∧ high s false = 1 - g.d true * solution g := by
  have y := fixed e false
  have x := fixed e true
  simp only [step,Bool.not_false,Bool.not_true,zero] at x y
  have pos := (e.pn true []).trans (extremes e true []).2
  rw [max_eq_right (mul_nonneg (g.pos _).le pos)] at y
  rw [y] at x
  have d := denominator (g.pos true) (g.lt true) (g.lt false)
  have v : high s true = solution g := by
    unfold solution share
    rcases le_total (g.floor false) (g.d false*(1-g.d true*high s true)) with h|h
    · rw [max_eq_right h] at x
      rw [min_eq_right (show (1-g.d false)/(1-g.d true*g.d false) ≤ 1-g.floor false from
        (div_le_iff₀ d).2 (by
          nlinarith only [x,mul_nonneg (show 0 ≤ 1-g.floor false-high s true by linarith) d.le]))]
      exact (eq_div_iff d.ne').2 (by linarith)
    · rw [max_eq_left h] at x
      rw [min_eq_left ((le_div_iff₀ d).2 (by rw [← x]; linarith))]
      exact x
  exact ⟨v,by rw [y,v]⟩

theorem noExit (e : SPE g s) (zero : ∀ i, g.floor i = 0) (h : Hist) :
    s.p true h = share (g.d true) (g.d false) := by
  rw [(immediate e true h).1,(rubinstein e (zero true)).1,solution,zero,sub_zero]
  exact min_eq_right (shareFacts (g.pos _) (g.lt _) (g.pos _) (g.lt _)).2.1.le

theorem outsideOption (e : SPE g s) (zero : g.floor true = 0) (h : Hist) :
    s.r true h = max (g.floor false) (1-share (g.d true) (g.d false)) := by
  rw [(immediate e true h).2.1,(rubinstein e zero).1,solution]
  rcases le_total (1-g.floor false) (share (g.d true) (g.d false)) with a|a
  · rw [min_eq_left a,max_eq_left (by linarith)]; ring
  · rw [min_eq_right a,max_eq_right (by linarith)]

/-- An explicit stationary strategy. Ties are accepted. -/
def policy (g : Game) (v : Bool → ℝ) (i : Bool) (z : Share) : Move :=
  if 1-v i ≤ z.val then take else if g.floor (!i) ≤ g.d (!i)*v (!i) then wait else quit

def stationary (g : Game) (v : Bool → ℝ) (ok : ∀ i, 0 ≤ v i ∧ v i ≤ 1) : Profile where
  offer i _ := ⟨1-v i,sub_nonneg.mpr (ok i).2,sub_le_self _ (ok i).1⟩
  reply i _ := policy g v i
  p i _ := v i
  r i _ := 1-v i

theorem implement (v : Bool → ℝ) (ok : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (fp : ∀ i, v i = step g i (v (!i)))
    (safe : ∀ i, g.d i*(1-v (!i)) ≤ v i) : SPE g (stationary g v ok) := by
  refine ⟨fun i _ => (ok i).1, fun i _ => sub_nonneg.mpr (ok i).2,
    fun i _ => by simp [stationary], ?_, ?_, ?_, ?_⟩
  · intros; simp [stationary,policy,prop]
  · intros; simp [stationary,policy,resp]
  · intro i h z
    simp only [stationary,policy]
    split
    · simp only [prop]; linarith
    · split
      · exact safe i
      · exact (ok i).1
  · intro i h z m
    have f := fp i
    unfold step at f
    simp only [stationary,policy]
    split
    · have l := le_max_left (g.floor (!i)) (g.d (!i)*v (!i))
      have r := le_max_right (g.floor (!i)) (g.d (!i)*v (!i))
      cases m <;> simp only [resp] <;> linarith
    · split
      next hle =>
        rw [max_eq_right hle] at f
        cases m <;> simp only [resp] <;> linarith
      next hle =>
        rw [max_eq_left (le_of_not_ge hle)] at f
        cases m <;> simp only [resp] <;> linarith

theorem existsSPE (g : Game) (zero : g.floor true = 0) : ∃ s, SPE g s := by
  let a := g.d true
  let b := g.d false
  let c := g.floor false
  let x := solution g
  let y := 1-a*x
  have ap : 0 < a := g.pos _
  have al : a < 1 := g.lt _
  have bp : 0 < b := g.pos _
  have bl : b < 1 := g.lt _
  obtain ⟨sp,sl,sf⟩ := shareFacts ap al bp bl
  have xp : 0 < x := lt_min (sub_pos.mpr (g.small _)) sp
  have xl : x < 1 := lt_of_le_of_lt (min_le_right _ _) sl
  have yp : 0 < y := by unfold y; nlinarith
  have yl : y ≤ 1 := sub_le_self _ (mul_pos ap xp).le
  have eq : x = 1-max c (b*y) := by
    change min (1-c) (share a b) = 1-max c (b*(1-a*min (1-c) (share a b)))
    rcases le_total (1-c) (share a b) with k|k
    · rw [min_eq_left k,max_eq_left]
      have d := denominator ap al bl
      nlinarith only [sf,mul_nonneg d.le (sub_nonneg.mpr k)]
    · rw [min_eq_right k,max_eq_right (by linarith)]
      exact sf
  let v := fun i : Bool => if i then x else y
  have ok : ∀ i, 0 ≤ v i ∧ v i ≤ 1 := by
    intro i; cases i; exact ⟨yp.le,yl⟩; exact ⟨xp.le,xl.le⟩
  refine ⟨_, implement v ok ?_ ?_⟩
  · intro i
    cases i
    · simp only [step,Bool.not_false,zero,v,if_true,Bool.false_eq_true,if_false]
      rw [max_eq_right (mul_pos ap xp).le]
    · exact eq
  · intro i
    cases i
    · change b*(1-x) ≤ y
      unfold y
      nlinarith
    · change a*(1-y) ≤ x
      unfold y
      nlinarith [mul_lt_mul_of_pos_right al (mul_pos ap xp)]

/-- In the no-exit game even off-path actions are pinned down. -/
theorem allReplies (e : SPE g s) (zero : ∀ i, g.floor i = 0) (i : Bool)
    (h : Hist) (z : Share) :
    s.reply i h z = if 1-high s i ≤ z.val then take else wait := by
  have pv : 0 < high s (!i) := by
    have u := (extremes e i []).2
    rw [collapse e i] at u
    have l := (extremes e i []).1
    have b := pUpper e i []
    have f := fixed e (!i)
    simp only [step,Bool.not_not,zero] at f
    rw [f,max_eq_right (mul_nonneg (g.pos i).le ((e.pn i []).trans
      (extremes e i []).2))]
    rw [collapse e i]
    nlinarith [g.lt i,g.pos i]
  have k := fixed e i
  rw [step,zero,max_eq_right (mul_pos (g.pos (!i)) pv).le] at k
  have v := (immediate e (!i) (z::h)).1
  have a := e.bestR i h z take
  have b := e.bestR i h z wait
  have m := immediate e i h
  split
  next l =>
    rcases l.eq_or_lt with eq|lt
    · have zz : z = s.offer i h := Subtype.ext (eq.symm.trans m.2.2.2.symm)
      rw [zz]; exact m.2.2.1
    · cases t : s.reply i h z with
      | take => rfl
      | quit =>
        rw [t] at a
        simp only [resp,zero] at a
        nlinarith [mul_pos (g.pos (!i)) pv]
      | wait =>
        rw [t] at a
        simp only [resp,v] at a
        linarith
  next l =>
    cases t : s.reply i h z with
    | wait => rfl
    | take =>
      rw [t] at b
      simp only [resp,v] at b
      linarith
    | quit =>
      rw [t] at b
      simp only [resp,v,zero] at b
      linarith [mul_pos (g.pos (!i)) pv]

/-- Rubinstein (1982), Perfect Equilibrium in a Bargaining Model, Conclusion 2, p. 108,
fixed discount factors. See papers/README.md. We use strict interior discounts. -/
theorem uniqueSPE (g : Game) (zero : ∀ i, g.floor i = 0) : ∃! s, SPE g s := by
  obtain ⟨s,e⟩ := existsSPE g (zero true)
  refine ⟨s,e,?_⟩
  intro t d
  have v : ∀ i, high t i = high s i := by
    intro i
    cases i
    · exact (rubinstein d (zero true)).2.trans (rubinstein e (zero true)).2.symm
    · exact (rubinstein d (zero true)).1.trans (rubinstein e (zero true)).1.symm
  have o : t.offer = s.offer := by
    funext i h
    apply Subtype.ext
    rw [(immediate d i h).2.2.2,(immediate e i h).2.2.2,v]
  have a : t.reply = s.reply := by
    funext i h z
    rw [allReplies d zero,allReplies e zero,v]
  have p : t.p = s.p := by
    funext i h
    rw [(immediate d i h).1,(immediate e i h).1,v]
  have r : t.r = s.r := by
    funext i h
    rw [(immediate d i h).2.1,(immediate e i h).2.1,v]
  cases s
  cases t
  simp_all only

/-- A deviation starting just after any offer, including off-path offers. -/
inductive ResponseDeviation (g : Game) (s : Profile) (i : Bool) (h : Hist) (z : Share) :
    ℝ → Prop
  | takeNow : ResponseDeviation g s i h z z.val
  | quitNow : ResponseDeviation g s i h z (g.floor (!i))
  | counter {v} : Deviation g s true (!i) (z::h) v →
      ResponseDeviation g s i h z (g.d (!i)*v)

theorem noResponseDeviation (e : SPE g s) {i : Bool} {h : Hist} {z : Share} {v : ℝ}
    (dv : ResponseDeviation g s i h z v) : v ≤ resp g s i h z (s.reply i h z) := by
  cases dv with
  | takeNow => exact e.bestR i h z take
  | quitNow => exact e.bestR i h z quit
  | counter alt =>
    exact (mul_le_mul_of_nonneg_left (noDeviation e alt) (g.pos (!i)).le).trans
      (e.bestR i h z wait)

end Papers.Rubinstein1982
