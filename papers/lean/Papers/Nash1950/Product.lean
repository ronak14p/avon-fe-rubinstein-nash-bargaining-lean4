import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two-person bargaining in gains above disagreement. -/
noncomputable section
namespace Papers.Nash1950
open Set
abbrev Point := ℝ × ℝ

structure Domain (S : Set Point) : Prop where
  compact : IsCompact S
  zero : (0,0) ∈ S
  essential : ∃ z ∈ S, 0 < z.1 ∧ 0 < z.2
  mix : ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ((1-t)*x.1+t*y.1, (1-t)*x.2+t*y.2) ∈ S

def Wins (S : Set Point) (x : Point) : Prop :=
  x ∈ S ∩ Ici (0,0) ∧ ∀ y ∈ S ∩ Ici (0,0), y.1*y.2 ≤ x.1*x.2

def units (a b : ℝ) (x : Point) : Point := (x.1/a, x.2/b)

structure Axioms (f : Set Point → Point) : Prop where
  feasible : ∀ S, Domain S → f S ∈ S
  /-- Nash's assumption (6) excludes a strict improvement for both players. -/
  pareto : ∀ S, Domain S → ∀ y ∈ S, ¬ ((f S).1 < y.1 ∧ (f S).2 < y.2)
  symmetry : ∀ S, Domain S → (∀ z ∈ S, z.swap ∈ S) → (f S).1 = (f S).2
  scale : ∀ S, Domain S → ∀ a b : ℝ, 0 < a → 0 < b → f (units a b '' S) = units a b (f S)
  iia : ∀ S T, Domain S → Domain T → T ⊆ S → f S ∈ T → f T = f S

variable {S : Set Point} {x : Point}

theorem rescale (h : Domain S) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Domain (units a b '' S) := by
  refine ⟨h.compact.image (by unfold units; fun_prop), ⟨_,h.zero,by simp [units]⟩, ?_, ?_⟩
  · obtain ⟨z,hz,p,q⟩ := h.essential
    exact ⟨_,⟨z,hz,rfl⟩,div_pos p ha,div_pos q hb⟩
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ t p q
    refine ⟨_,h.mix u hu v hv t p q,?_⟩
    simp only [units, Prod.mk.injEq]
    constructor <;> ring

theorem optimum (h : Domain S) : ∃ x, Wins S x := by
  obtain ⟨z,hz,m⟩ := (h.compact.inter_right (isClosed_Ici (a := ((0,0) : Point)))).exists_isMaxOn
    ⟨_,h.zero,⟨le_rfl,le_rfl⟩⟩
    (f := fun z => z.1*z.2) (by fun_prop)
  exact ⟨z,hz,fun _ hy => m hy⟩

theorem gains (h : Domain S) (w : Wins S x) : 0 < x.1 ∧ 0 < x.2 := by
  obtain ⟨z,hz,a,b⟩ := h.essential
  have m := lt_of_lt_of_le (mul_pos a b) (w.2 z ⟨hz,a.le,b.le⟩)
  obtain ⟨p,q⟩ := w.1.2
  exact ⟨pos_of_mul_pos_left m q,pos_of_mul_pos_right m p⟩

theorem scaledWin (w : Wins S x) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Wins (units a b '' S) (units a b x) := by
  refine ⟨⟨⟨_,w.1.1,rfl⟩,div_nonneg w.1.2.1 ha.le,div_nonneg w.1.2.2 hb.le⟩,?_⟩
  rintro _ ⟨⟨z,hz,rfl⟩,p,q⟩
  change 0 ≤ z.1/a at p
  change 0 ≤ z.2/b at q
  rw [le_div_iff₀ ha,zero_mul] at p
  rw [le_div_iff₀ hb,zero_mul] at q
  simp only [units, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (w.2 z ⟨hz,p,q⟩) (mul_pos ha hb).le

open Filter Topology
theorem tangent (h : Domain S) (w : Wins S (1,1)) (z : Point) (hz : z ∈ S) :
    z.1 + z.2 ≤ 2 := by
  by_contra! bad
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 ∧ 0 < 1-t+t*z.1 ∧ 0 < 1-t+t*z.2 ∧
      0 < z.1+z.2-2+t*(1-z.1)*(1-z.2) := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    refine (eventually_lt_nhds zero_lt_one).and (Eventually.and ?_ (Eventually.and ?_ ?_))
    all_goals
      apply continuousAt_const.eventually_lt (by fun_prop)
      simp <;> linarith
  obtain ⟨t,ht,tl,p,q,k⟩ := (Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin) ev).exists
  change 0 < t at ht
  have m := w.2 _ ⟨h.mix _ w.1.1 _ hz t ht.le tl.le, by simpa using p.le, by simpa using q.le⟩
  dsimp at m
  nlinarith only [m,mul_pos ht k]

theorem normalized (h : Domain S) (w : Wins S x) :
    Wins (units x.1 x.2 '' S) (1,1) := by
  obtain ⟨a,b⟩ := gains h w
  simpa only [units, div_self a.ne', div_self b.ne'] using scaledWin w a b

theorem uniqueWin (h : Domain S) (w : Wins S x) {y : Point} (v : Wins S y) :
    y = x := by
  obtain ⟨a,b⟩ := gains h w
  have u := scaledWin v a b
  have m := normalized h w
  have i := tangent (rescale h a b) m _ u.1.1
  have j := u.2 _ m.1
  obtain ⟨p,q⟩ := u.1.2
  let z := units x.1 x.2 y
  change z.1 + z.2 ≤ 2 at i
  change 1*1 ≤ z.1*z.2 at j
  have eq : z.1 = z.2 := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    nlinarith [mul_nonneg (sub_nonneg.mpr i) (show 0 ≤ 2+z.1+z.2 by
      change 0 ≤ z.1 at p
      change 0 ≤ z.2 at q
      linarith)]
  rw [← eq] at i j
  change 0 ≤ z.1 at p
  have e : z.1 = 1 := by nlinarith
  exact Prod.ext ((div_eq_one_iff_eq a.ne').mp e) ((div_eq_one_iff_eq b.ne').mp (eq.symm.trans e))

def triangle (l : ℝ) : Set Point := Icc (l,l) (2-l,2-l) ∩ {z | z.1 + z.2 ≤ 2}

theorem inside {l : ℝ} (z : Point) :
    z ∈ triangle l ↔ l ≤ z.1 ∧ l ≤ z.2 ∧ z.1+z.2 ≤ 2 := by
  change ((l ≤ z.1 ∧ l ≤ z.2) ∧ (z.1 ≤ 2-l ∧ z.2 ≤ 2-l)) ∧ z.1+z.2 ≤ 2 ↔ _
  constructor
  · exact fun h => ⟨h.1.1.1,h.1.1.2,h.2⟩
  · rintro ⟨a,b,c⟩
    exact ⟨⟨⟨a,b⟩,by constructor <;> linarith⟩,c⟩

theorem triDomain {l : ℝ} (hl : l ≤ 0) : Domain (triangle l) := by
  refine ⟨isCompact_Icc.inter_right (isClosed_le (continuous_fst.add continuous_snd)
    continuous_const), (inside _).2 ⟨hl,hl,by norm_num⟩, ⟨(1,1),(inside _).2
      ⟨by dsimp; linarith,by dsimp; linarith,by norm_num⟩,by norm_num⟩, ?_⟩
  intro x hx y hy t p q
  obtain ⟨a,b,c⟩ := (inside x).1 hx
  obtain ⟨d,e,f⟩ := (inside y).1 hy
  have k := sub_nonneg.mpr q
  apply (inside _).2
  dsimp
  refine ⟨?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left a k,mul_le_mul_of_nonneg_left d p]
  · nlinarith [mul_le_mul_of_nonneg_left b k,mul_le_mul_of_nonneg_left e p]
  · nlinarith [mul_le_mul_of_nonneg_left c k,mul_le_mul_of_nonneg_left f p]

/-- Nash (1950), The Bargaining Problem, pp. 158–159, assumptions (6)–(8)
and the product characterization. See papers/README.md. -/
theorem nash1950 {f : Set Point → Point} (hf : Axioms f) (h : Domain S)
    (w : Wins S x) : f S = x := by
  obtain ⟨a,b⟩ := gains h w
  have dom := rescale h a b
  have u := normalized h w
  obtain ⟨l₁,h₁⟩ := (dom.compact.image continuous_fst).bddBelow
  obtain ⟨l₂,h₂⟩ := (dom.compact.image continuous_snd).bddBelow
  let l := min 0 (min l₁ l₂)
  have hl : l ≤ 0 := min_le_left _ _
  have td := triDomain hl
  have sub : units x.1 x.2 '' S ⊆ triangle l := by
    intro z hz
    exact (inside _).2 ⟨(min_le_of_right_le (min_le_left _ _)).trans (h₁ ⟨z,hz,rfl⟩),
      (min_le_of_right_le (min_le_right _ _)).trans (h₂ ⟨z,hz,rfl⟩),tangent dom u z hz⟩
  have sym := hf.symmetry _ td (by
    intro z hz
    obtain ⟨i,j,c⟩ := (inside z).1 hz
    exact (inside _).2 ⟨j,i,by simpa [add_comm] using c⟩)
  have sum := ((inside _).1 (hf.feasible _ td)).2.2
  have lower : 1 ≤ (f (triangle l)).1 := by
    by_contra! lt
    exact hf.pareto _ td (1,1) (sub u.1.1) ⟨lt, sym ▸ lt⟩
  have et : f (triangle l) = (1,1) := by
    apply Prod.ext <;> dsimp <;> linarith
  have mem := u.1.1
  rw [← et] at mem
  have e := hf.iia _ _ td dom sub mem
  rw [hf.scale S h _ _ a b,et] at e
  exact Prod.ext ((div_eq_one_iff_eq a.ne').mp (congrArg Prod.fst e))
    ((div_eq_one_iff_eq b.ne').mp (congrArg Prod.snd e))

theorem productAxioms {f : Set Point → Point} (w : ∀ T, Domain T → Wins T (f T)) :
    Axioms f := by
  refine ⟨fun T h => (w T h).1.1, ?_, ?_, ?_, ?_⟩
  · rintro T h y hy ⟨a,b⟩
    obtain ⟨p,q⟩ := gains h (w T h)
    have m := (w T h).2 y ⟨hy,(p.trans a).le,(q.trans b).le⟩
    exact (mul_lt_mul_of_pos_right a q |>.trans (mul_lt_mul_of_pos_left b (p.trans a))).not_ge m
  · intro T h sw
    have g := (w T h).1.2
    have e : (f T).swap = f T := uniqueWin h (w T h) ⟨⟨sw _ (w T h).1.1,g.2,g.1⟩,by
      intro z hz
      simpa [mul_comm] using (w T h).2 z hz⟩
    exact congrArg Prod.snd e
  · intro T h a b ha hb
    exact uniqueWin (rescale h ha hb) (scaledWin (w T h) ha hb) (w _ (rescale h ha hb))
  · intro T U ht hu sub m
    exact uniqueWin hu ⟨⟨m,(w T ht).1.2⟩,fun z hz => (w T ht).2 z ⟨sub hz.1,hz.2⟩⟩ (w U hu)

theorem existsRule : ∃ f, Axioms f := by
  classical
  let f := fun T => if h : Domain T then (optimum h).choose else (0,0)
  refine ⟨f,productAxioms ?_⟩
  intro T h
  simpa only [f,dif_pos h] using (optimum h).choose_spec

def weighted (p x : ℝ) := x ^ p * (1-x) ^ (1-p)

theorem asymmetric {p x : ℝ} (hp : 0 < p) (hq : p < 1) (hx : 0 ≤ x) (hy : x ≤ 1)
    (ne : x ≠ p) : weighted p x < weighted p p := by
  have h := sub_pos.mpr hq
  have k := sub_nonneg.mpr hy
  have neq : x/p ≠ (1-x)/(1-p) := by
    intro eq
    have e := (div_eq_div_iff hp.ne' h.ne').mp eq
    exact ne (by linarith)
  have g := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos hp h
    (div_nonneg hx hp.le) (div_nonneg k h.le) (by ring)).2 neq
  rw [Real.div_rpow hx hp.le,Real.div_rpow k h.le,div_mul_div_comm,
    mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ h.ne'] at g
  rw [show x + (1-x) = 1 by ring] at g
  exact (div_lt_one (mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos h _))).mp g

theorem characterization (f : Set Point → Point) :
    Axioms f ↔ ∀ T, Domain T → Wins T (f T) := by
  refine ⟨?_,productAxioms⟩
  intro hf T h
  obtain ⟨y,w⟩ := optimum h
  rw [nash1950 hf h w]
  exact w

theorem uniqueOptimum (h : Domain S) : ∃! y, Wins S y := by
  obtain ⟨y,w⟩ := optimum h
  exact ⟨y,w,fun _ v => uniqueWin h w v⟩

end Papers.Nash1950
