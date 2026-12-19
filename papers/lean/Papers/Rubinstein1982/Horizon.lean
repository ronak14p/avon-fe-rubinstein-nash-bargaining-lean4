import Papers.Rubinstein1982.Offers

/-! Backward induction, deadlines and the first binding date. -/
noncomputable section
namespace Papers.Rubinstein1982
open Filter Topology

/-- The proposer keeps the residual. At zero rounds both players get zero. -/
def rounds (a b : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1-b*rounds b a n

variable {a b : ℝ}
theorem feasibleRounds (ap : 0 < a) (al : a < 1) (bp : 0 < b) (bl : b < 1) (n : ℕ) :
    0 ≤ rounds a b n ∧ rounds a b n ≤ 1 := by
  induction n generalizing a b with
  | zero => simp [rounds]
  | succ n ih =>
    obtain ⟨l,u⟩ := ih bp bl ap al
    rw [rounds]
    constructor <;> nlinarith

/-- A decision with a known continuation. Strictly acceptable offers can be
deviations even if the response to the indifferent offer is unspecified. -/
structure Stage (k loss p r : ℝ) : Prop where
  pn : 0 ≤ p
  respond : k ≤ r
  improve : ∀ z : Share, k < z.val → 1-z.val ≤ p
  outcome : p+r = 1 ∨ p+r ≤ loss

theorem backward {k loss p r : ℝ} (kn : 0 ≤ k) (lt : loss < 1)
    (s : Stage k loss p r) : p = 1-k ∧ r = k ∧ p+r = 1 := by
  have l : 1-k ≤ p := by
    by_contra! h
    let z : Share := ⟨(k+1-p)/2,by constructor <;> linarith [s.pn]⟩
    have m := s.improve z (by dsimp [z]; linarith)
    dsimp [z] at m
    linarith
  rcases s.outcome with h|h <;> have := s.respond
  · exact ⟨by linarith,by linarith,h⟩
  · linarith

theorem realizeStage {k loss : ℝ} (ku : k ≤ 1) : Stage k loss (1-k) k :=
  ⟨sub_nonneg.mpr ku,le_rfl,fun _ h => by linarith,Or.inl (by ring)⟩

/-- Continuation paths may depend on the full history. Every strict improvement
over the responder's continuation at that particular successor must be available. -/
structure Deadline (g : Game) (p r : ℕ → Bool → Hist → ℝ) : Prop where
  endP : ∀ i h, p 0 i h = 0
  endR : ∀ i h, r 0 i h = 0
  pn : ∀ n i h, 0 ≤ p (n+1) i h
  outcome : ∀ n i h, ∃ z : Share,
    g.d (!i)*p n (!i) (z::h) ≤ r (n+1) i h ∧
    (p (n+1) i h+r (n+1) i h = 1 ∨
     p (n+1) i h+r (n+1) i h ≤ max (g.d true) (g.d false))
  dev : ∀ n i h (z : Share), g.d (!i)*p n (!i) (z::h) < z.val → 1-z.val ≤ p (n+1) i h

theorem deadlineValue {g : Game} {p r : ℕ → Bool → Hist → ℝ}
    (d : Deadline g p r) (n : ℕ) (i : Bool) (h : Hist) :
    p n i h = rounds (g.d i) (g.d (!i)) n ∧
    (n ≠ 0 → p n i h + r n i h = 1) := by
  induction n generalizing i h with
  | zero => simp [rounds,d.endP]
  | succ n ih =>
    obtain ⟨z,k,u⟩ := d.outcome n i h
    rw [(ih (!i) _).1,Bool.not_not] at k
    have kn := mul_nonneg (g.pos (!i)).le
      (feasibleRounds (g.pos (!i)) (g.lt _) (g.pos i) (g.lt _) n).1
    have m := backward kn (max_lt (g.lt true) (g.lt false))
      (p := p (n+1) i h) (r := r (n+1) i h)
      ⟨d.pn n i h,k,fun w hw => d.dev n i h w (by
        rw [(ih (!i) _).1,Bool.not_not]; exact hw),u⟩
    exact ⟨m.1,fun _ => m.2.2⟩

theorem twoStep (a b : ℝ) (n : ℕ) :
    rounds a b (n+2) = 1-b + (a*b)*rounds a b n := by
  rw [rounds,rounds]; ring

theorem parity (d : 0 < 1-a*b) (n : ℕ) :
    rounds a b (2*n) = (1-(a*b)^n)*share a b ∧
    rounds a b (2*n+1) = share a b + (a*b)^n*(1-share a b) := by
  have eq : share a b*(1-a*b) = 1-b := div_mul_cancel₀ _ d.ne'
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2+1=2*n+1+2 by omega,twoStep a b (2*n),twoStep a b (2*n+1),
      ih.1,ih.2,pow_succ]
    constructor <;> linarith

theorem deadlineWidth (d : 0 < 1-a*b) (n : ℕ) :
    rounds a b (2*n+1) - rounds a b (2*n) = (a*b)^n := by
  rw [(parity d n).1,(parity d n).2]; ring

theorem deadlineLimit (ap : 0 < a) (al : a < 1) (bp : 0 < b) (bl : b < 1) :
    Tendsto (rounds a b) atTop (𝓝 (share a b)) := by
  have d := denominator ap al bl
  have m := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_pos ap bp).le (by linarith : a*b < 1)
  have t : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    exact eventually_atTop.2 ⟨2*k,fun n hn => by omega⟩
  obtain ⟨u,v,_⟩ := shareFacts ap al bp bl
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (m.comp t)
  intro n
  change dist _ _ ≤ (a*b)^(n/2)
  rw [Real.dist_eq,abs_le]
  have q : 0 ≤ (a*b)^(n/2) := by positivity
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h|h
  · rw [show rounds a b n = _ from (congrArg (rounds a b) h).trans (parity d (n/2)).1]
    constructor <;> nlinarith
  · rw [show rounds a b n = _ from (congrArg (rounds a b) h).trans (parity d (n/2)).2]
    constructor <;> nlinarith

/-- Two-offer recursion with a responder exit floor 1-C at first-player nodes. -/
def capped (a b C seed : ℝ) : ℕ → ℝ
  | 0 => seed
  | n+1 => min C (1-b+(a*b)*capped a b C seed n)

theorem clipStep {C t : ℝ} (d : 0 < 1-a*b) (q : 0 ≤ a*b)
    (below : t ≤ C ∨ C ≤ share a b) :
    min C (1-b+a*b*min C t) = min C (1-b+a*b*t) := by
  rcases le_total t C with h|h
  · rw [min_eq_right h]
  · rcases below with m|l
    · rw [min_eq_right m]
    · have k := (le_div_iff₀ d).1 l
      rw [min_eq_left h,min_eq_left (show C ≤ 1-b+a*b*C by linarith),
        min_eq_left (by nlinarith [mul_le_mul_of_nonneg_left h q])]

theorem cappedFormula {C seed : ℝ} (d : 0 < 1-a*b) (q : 0 ≤ a*b)
    (start : seed ≤ C) (n : ℕ) :
    capped a b C seed n = min C (share a b + (a*b)^n*(seed-share a b)) := by
  have eq : share a b*(1-a*b) = 1-b := div_mul_cancel₀ _ d.ne'
  induction n with
  | zero => simp [capped,min_eq_right start]
  | succ n ih =>
    have below : share a b+(a*b)^n*(seed-share a b) ≤ C ∨ C ≤ share a b := by
      rcases le_total C (share a b) with h|h
      · exact Or.inr h
      · have m := pow_le_one₀ q (show a*b ≤ 1 by linarith) (n := n)
        have p := pow_nonneg q n
        left
        nlinarith [mul_le_mul_of_nonneg_left start p,
          mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr h)]
    rw [capped,ih,clipStep d q below,pow_succ]
    congr 1
    linarith

theorem firstBinding {C : ℝ} (d : 0 < 1-a*b) (q : 0 ≤ a*b) (c : 0 ≤ C) (n : ℕ) :
    capped a b C 0 n = C ↔ (a*b)^n*share a b ≤ share a b-C := by
  rw [cappedFormula d q c,min_eq_left_iff]
  constructor <;> intro h <;> linarith

theorem deadlineExists (g : Game) : ∃ p r, Deadline g p r := by
  let p := fun (n : ℕ) (i : Bool) (_ : Hist) => rounds (g.d i) (g.d (!i)) n
  let r := fun (n : ℕ) (i : Bool) (h : Hist) => if n = 0 then 0 else 1-p n i h
  refine ⟨p,r,fun _ _ => rfl,fun _ _ => rfl,fun n i _ =>
    (feasibleRounds (g.pos i) (g.lt _) (g.pos (!i)) (g.lt _) _).1,?_,?_⟩
  · intro n i h
    refine ⟨⟨0,by norm_num⟩,?_,Or.inl ?_⟩ <;> simp [r,p,rounds]
  · intro n i h z hz
    simp only [p,Bool.not_not,rounds] at hz ⊢
    linarith

/-- One offer at a time, with the responder's current and next floors swapped. -/
def withExit (a b c₁ c₂ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1-max c₂ (b*withExit b a c₂ c₁ n)

theorem exitBounds {c₁ c₂ : ℝ} (ap : 0 < a) (al : a < 1) (bp : 0 < b) (bl : b < 1)
    (c : c₁ ≤ 1) (d : c₂ ≤ 1) (n : ℕ) :
    0 ≤ withExit a b c₁ c₂ n ∧ withExit a b c₁ c₂ n ≤ 1 := by
  induction n generalizing a b c₁ c₂ with
  | zero => simp [withExit]
  | succ n ih =>
    obtain ⟨l,u⟩ := ih bp bl ap al d c
    rw [withExit]
    exact ⟨sub_nonneg.mpr (max_le d (by nlinarith)),
      sub_le_self _ ((mul_nonneg bp.le l).trans (le_max_right _ _))⟩

theorem exitParity {c : ℝ} (ap : 0 < a) (al : a < 1) (bp : 0 < b) (bl : b < 1)
    (cn : 0 ≤ c) (cl : c < 1) (n : ℕ) :
    withExit a b 0 c (2*n) = capped a b (1-c) 0 n ∧
    withExit a b 0 c (2*n+1) = capped a b (1-c) (1-c) n := by
  have pair (j : ℕ) : withExit a b 0 c (j+2) =
      min (1-c) (1-b+a*b*withExit a b 0 c j) := by
    have l := (exitBounds ap al bp bl zero_le_one cl.le j).1
    rw [withExit,withExit,max_eq_right (mul_nonneg ap.le l)]
    rcases le_total c (b*(1-a*withExit a b 0 c j)) with h|h
    · rw [max_eq_right h,min_eq_right (by linarith)]
      ring
    · rw [max_eq_left h,min_eq_left (by linarith)]
  induction n with
  | zero => simp [withExit,capped,max_eq_left cn]
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2+1=2*n+1+2 by omega,pair,pair,ih.1,ih.2,capped,capped]
    exact ⟨rfl,rfl⟩

end Papers.Rubinstein1982
