import Papers.Rubinstein1982.Horizon
import Papers.Nash1950.Product
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The time-preference model. Rates are positive and the meeting interval
approaches zero through positive values. -/
noncomputable section
namespace Papers.BinmoreRubinsteinWolinsky1986
open Filter Topology Real Papers.Rubinstein1982 Papers.Nash1950

def disc (u t : ℝ) := exp (-(u*t))
def weight (u v : ℝ) := v/(u+v)
def premium (u v t : ℝ) := share (disc u t) (disc v t)-weight u v
def slope (u v : ℝ) := u*weight u v

variable {u v t : ℝ}

theorem discount (hu : 0 < u) (ht : 0 < t) : 0 < disc u t ∧ disc u t < 1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hu ht))⟩

theorem weights (hu : 0 < u) (hv : 0 < v) :
    0 < weight u v ∧ weight u v < 1 ∧ weight u v + weight v u = 1 := by
  unfold weight
  refine ⟨by positivity,(div_lt_one (by positivity)).2 (by linarith),?_⟩
  rw [add_comm v u,← add_div,add_comm v u,div_self (by positivity)]

theorem lowerShare (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) :
    weight u v ≤ share (disc u t) (disc v t) := by
  obtain ⟨ap,al⟩ := discount hu ht
  obtain ⟨_,bl⟩ := discount hv ht
  have den := denominator ap al bl
  obtain ⟨p,_,sum⟩ := weights hu hv
  have q := (weights hv hu).1
  have h := convexOn_exp.2 (Set.mem_univ (-(u*t)+ -(v*t))) (Set.mem_univ 0) p.le q.le sum
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at h
  have key : weight u v * (-(u*t)+ -(v*t)) = -(v*t) := by
    unfold weight
    field_simp
    ring
  rw [key,exp_add] at h
  apply (le_div_iff₀ den).2
  unfold disc
  linarith

theorem dual (a b : ℝ) (d : 0 < 1-a*b) :
    share a b = 1-b*share b a := by
  have e : share a b * (1-a*b) = 1-b := div_mul_cancel₀ _ d.ne'
  have f : share b a * (1-a*b) = 1-a := by
    unfold share
    rw [mul_comm b a,div_mul_cancel₀ _ d.ne']
  apply mul_right_cancel₀ d.ne'
  linarith only [e,congrArg (fun z : ℝ => b*z) f]

theorem intervalBound (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) :
    0 ≤ premium u v t ∧ premium u v t ≤ weight v u*(1-disc v t) ∧
    weight v u*(1-disc v t) ≤ slope u v*t := by
  obtain ⟨ap,al⟩ := discount hu ht
  obtain ⟨bp,bl⟩ := discount hv ht
  obtain ⟨q,_,sum⟩ := weights hv hu
  refine ⟨sub_nonneg.mpr (lowerShare hu hv ht),?_,?_⟩
  · unfold premium
    rw [dual _ _ (denominator ap al bl)]
    linarith [mul_le_mul_of_nonneg_left (lowerShare hv hu ht) bp.le]
  · have h : 1-disc v t ≤ v*t := by unfold disc; linarith [add_one_le_exp (-(v*t))]
    apply (mul_le_mul_of_nonneg_left h q.le).trans
    unfold slope weight
    rw [add_comm v u]
    exact le_of_eq (by ring)

theorem patience (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun t => share (disc u t) (disc v t)) (𝓝[>] 0) (𝓝 (weight u v)) := by
  have z : Tendsto (fun t => slope u v*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := slope u v)).mul
      (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ z
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨p,q,r⟩ := intervalBound hu hv ht
  unfold premium at p
  rw [Real.dist_eq,abs_of_nonneg p]
  exact q.trans r

theorem nashLimit (hu : 0 < u) (hv : 0 < v) {x : ℝ}
    (hx : 0 ≤ x) (hy : x ≤ 1) (ne : x ≠ weight u v) :
    weighted (weight u v) x < weighted (weight u v) (weight u v) :=
  asymmetric (weights hu hv).1 (weights hu hv).2.1 hx hy ne

/-- A bound on the gap between the two possible orders, in player one's units. -/
theorem orderGap (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) :
    1-share (disc v t) (disc u t) ≤ weight u v ∧
    share (disc u t) (disc v t)-(1-share (disc v t) (disc u t)) ≤
      2*slope u v*t := by
  have w := (weights hu hv).2.2
  have e : slope v u = slope u v := by unfold slope weight; rw [add_comm v u]; ring
  have k := (intervalBound hu hv ht).2
  have l := (intervalBound hv hu ht).2
  have m := k.1.trans k.2
  have n := l.1.trans l.2
  rw [e] at n
  unfold premium at m n
  constructor <;> linarith [lowerShare hv hu ht]

theorem expLower (hv : 0 < v) : v*(1-v) ≤ 1-disc v 1 := by
  unfold disc
  rw [mul_one,exp_neg,← one_div]
  have h : 1/exp v ≤ 1/(1+v) := one_div_le_one_div_of_le (by positivity) (by
    linarith [add_one_le_exp v])
  have k : 1/(1+v) ≤ 1-v*(1-v) := (div_le_iff₀ (by positivity)).2 (by
    nlinarith only [show 0 ≤ v^3 by positivity])
  linarith

/-- Uniform sharpness over rates and intervals, distinct from a fixed-rate
small-time derivative. A constructive family already works at unit spacing. -/
theorem sharp {ε : ℝ} (pos : 0 < ε) (small : ε < 1) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ (1-ε)*slope u v < premium u v 1 := by
  let a := ε/2
  have ha : 0 < a := by unfold a; positivity
  let b := 1/a
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,a,hb,ha,?_⟩
  have inv : b*a = 1 := one_div_mul_cancel ha.ne'
  have w : weight b a < a*a := by
    apply (div_lt_iff₀ (by positivity : 0 < b+a)).2
    nlinarith only [congrArg (fun z : ℝ => z*a) inv,show 0 < a^3 by positivity]
  have k : slope b a ≤ a := by
    unfold slope weight
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
  obtain ⟨p,q⟩ := discount hb (by norm_num : (0:ℝ) < 1)
  obtain ⟨r,s⟩ := discount ha (by norm_num : (0:ℝ) < 1)
  have l : 1-disc a 1 ≤ share (disc b 1) (disc a 1) := by
    apply (le_div_iff₀ (denominator p q s)).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr s.le) (mul_pos p r).le]
  unfold premium
  have e : ε = 2*a := by unfold a; ring
  rw [e] at small ⊢
  nlinarith only [l,expLower ha,w,mul_le_mul_of_nonneg_left k (sub_pos.mpr small).le]


/-- Binmore, Rubinstein and Wolinsky (1986), The Nash Bargaining Solution in
Economic Modelling, Proposition 4, p. 183, time preference, linear shares. The function
is unconstrained at nonpositive spacings. See papers/README.md. -/
theorem strategicLimit (hu : 0 < u) (hv : 0 < v) (f : ℝ → ℝ)
    (eq : ∀ t, 0 < t → ∃ (g : Game) (s : Profile), SPE g s ∧ (∀ i, g.floor i = 0) ∧
      g.d true = disc u t ∧ g.d false = disc v t ∧ f t = s.p true []) :
    Tendsto f (𝓝[>] 0) (𝓝 (weight u v)) := by
  apply (patience hu hv).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨g,s,e,z,a,b,h⟩ := eq t ht
  rw [h,noExit e z,a,b]

/-- Both deadline parities are within tolerance iff both one-sided tests pass.
Waiting longer can make the even-round approximation worse. -/
theorem jointTest (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) (n : ℕ) (ε : ℝ) :
    let a := disc u t
    let b := disc v t
    let x := share a b
    let p := weight u v
    let q := (a*b)^n
    (|rounds a b (2*n)-p| ≤ ε ∧ |rounds a b (2*n+1)-p| ≤ ε) ↔
      q*x ≤ ε+premium u v t ∧ q*(1-x) ≤ ε-premium u v t := by
  obtain ⟨ap,al⟩ := discount hu ht
  obtain ⟨bp,bl⟩ := discount hv ht
  have d := denominator ap al bl
  have q := pow_nonneg (mul_pos ap bp).le n
  dsimp only
  rw [(parity d n).1,(parity d n).2,abs_le,abs_le]
  unfold premium
  constructor
  · rintro ⟨⟨a,b⟩,c,e⟩
    constructor <;> linarith
  · rintro ⟨a,b⟩
    constructor <;> constructor <;> linarith

/-- Supply the equilibrium witnesses for each positive spacing. -/
theorem realizeRates (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) :
    ∃ (g : Game) (s : Profile), SPE g s ∧ (∀ i, g.floor i = 0) ∧
      g.d true = disc u t ∧ g.d false = disc v t ∧
      share (disc u t) (disc v t) = s.p true [] := by
  let g : Game := {
    d := fun i => if i then disc u t else disc v t
    floor := fun _ => 0
    pos := by intro i; cases i; exact (discount hv ht).1; exact (discount hu ht).1
    lt := by intro i; cases i; exact (discount hv ht).2; exact (discount hu ht).2
    nonneg := fun _ => le_rfl
    small := fun _ => zero_lt_one }
  obtain ⟨s,e⟩ := existsSPE g rfl
  exact ⟨g,s,e,fun _ => rfl,rfl,rfl,(noExit e (fun _ => rfl) []).symm⟩

end Papers.BinmoreRubinsteinWolinsky1986
