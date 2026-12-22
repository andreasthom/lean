/-
Adapted from OpenAI, A hyperbolic group with no geometric CAT(0) action, Apache-2.0.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Geometry/HyperbolicGroups
Selected and ported to Lean 4.37.0 from IndexedFillingValue (lines 7100–7465 and 7539–7837).
-/
module
public import NonSofic.OpenAI.Comparison

@[expose] public section
noncomputable section
namespace OAI.HyperbolicObstruction
section

/-! Compact, finite Dirichlet midpoint problems have a unique stationary
polygon whenever their common local comparison gives the midpoint contraction.
The proof minimizes a weighted residual, not an unproved fixed-point premise. -/
open Set
namespace FiniteMidpointFixedPoint
variable {X P : Type*} [MetricSpace X] [TopologicalSpace P] [CompactSpace P]

abbrev left {n : ℕ} (i : Fin n) : Fin (n+2) := i.castSucc.castSucc
abbrev center {n : ℕ} (i : Fin n) : Fin (n+2) := i.castSucc.succ
abbrev right {n : ℕ} (i : Fin n) : Fin (n+2) := i.succ.succ

def weight (n : ℕ) (i : Fin (n+2)) : ℝ := 1+(i:ℝ)*((n+1:ℕ)-i)

lemma weight_pos (n : ℕ) (i : Fin (n+2)) : 0 < weight n i := by
  have hi : (i:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (show i.val ≤ n+1 from by omega)
  have hn : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
  dsimp [weight]
  nlinarith

lemma weight_le (n : ℕ) (i : Fin (n+2)) : weight n i ≤ (n+2:ℝ)^2+1 := by
  have hi : (i:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (show i.val ≤ n+1 from by omega)
  have hn : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
  have hnn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  dsimp [weight]
  push_cast at *
  nlinarith

lemma weight_neighbors (n : ℕ) (i : Fin n) :
    weight n (left i)+weight n (right i)=2*weight n (center i)-2 := by
  dsimp [weight,left,right,center]
  push_cast
  ring

/-- The compact finite Dirichlet problem. Boundary values are fixed, and
all interior coordinates satisfy the ordinary one-half neighbor estimate. -/
theorem exists_fixed [Nonempty P] (n : ℕ) (u : P → Fin (n+2) → X)
    (hu : ∀ i, Continuous (fun p => u p i)) (hinj : Function.Injective u)
    (T : P → P) (hT : ∀ i, Continuous (fun p => u (T p) i))
    (hleft : ∀ p q, u (T p) 0=u (T q) 0)
    (hright : ∀ p q, u (T p) (Fin.last (n+1))=u (T q) (Fin.last (n+1)))
    (hmid : ∀ p q (i : Fin n),
      dist (u (T p) (center i)) (u (T q) (center i)) ≤
        (dist (u p (left i)) (u q (left i))+dist (u p (right i)) (u q (right i)))/2) :
    ∃ p, T p=p := by
  let D : P → P → ℝ := fun p q => Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin (n+2) => dist (u p i) (u q i)/weight n i)
  have hD (p q : P) (i : Fin (n+2)) : dist (u p i) (u q i) ≤ weight n i*D p q := by
    have hh := Finset.le_sup' (s:=Finset.univ) (f:=fun i : Fin (n+2) =>
      dist (u p i) (u q i)/weight n i) (Finset.mem_univ i)
    change dist (u p i) (u q i)/weight n i ≤ D p q at hh
    simpa [mul_comm] using (div_le_iff₀ (weight_pos n i)).mp hh
  have hDn (p q : P) : 0 ≤ D p q := by
    have hh := hD p q 0
    have hn := dist_nonneg (x:=u p 0) (y:=u q 0)
    nlinarith [weight_pos n 0]
  let W : ℝ := (n+2:ℝ)^2+1
  have hW : 1 < W := by dsimp [W]; nlinarith [(Nat.cast_nonneg n : (0:ℝ)≤n)]
  let q : ℝ := 1-1/W
  have hq0 : 0 ≤ q := by dsimp [q]; have := (div_le_one (by linarith : 0<W)).mpr hW.le; linarith
  have hq1 : q<1 := by dsimp [q]; have := one_div_pos.mpr (by linarith : 0<W); linarith
  have hcontract (p s : P) : D (T p) (T s) ≤ q*D p s := by
    apply Finset.sup'_le
    intro i _
    apply (div_le_iff₀ (weight_pos n i)).mpr
    by_cases h0 : i=0
    · subst i
      rw [hleft,dist_self]
      exact mul_nonneg (mul_nonneg hq0 (hDn p s)) (weight_pos n 0).le
    by_cases hn : i=Fin.last (n+1)
    · subst i
      rw [hright,dist_self]
      exact mul_nonneg (mul_nonneg hq0 (hDn p s)) (weight_pos n _).le
    have hi0 : 0 < i.val := by by_contra hh; apply h0; apply Fin.ext; simp only [Fin.val_zero]; omega
    have hin : i.val < n+1 := by by_contra hh; apply hn; apply Fin.ext; simp; omega
    let j : Fin n := ⟨i.val-1,by omega⟩
    have hj : center j=i := by apply Fin.ext; dsimp [center,j]; omega
    have hb := hmid p s j
    have h1 := hD p s (left j)
    have h2 := hD p s (right j)
    have hw := weight_neighbors n j
    rw [hj] at hb hw
    have hsum : dist (u (T p) i) (u (T s) i) ≤ (weight n i-1)*D p s := by
      have he := congrArg (fun a : ℝ => a*D p s) hw
      nlinarith
    have hiW : weight n i≤W := weight_le n i
    have hwq : weight n i-1 ≤ q*weight n i := by
      dsimp [q]
      have hh := (div_le_one (by linarith : 0<W)).mpr hiW
      nlinarith [show (1/W)*weight n i=weight n i/W by ring]
    exact hsum.trans (by nlinarith [mul_le_mul_of_nonneg_right hwq (hDn p s)])
  have hcont : Continuous (fun p => D p (T p)) := by
    apply Continuous.finset_sup'_apply
    intro i _
    exact ((hu i).dist (hT i)).div_const _
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ : Set P).Nonempty)
    hcont.continuousOn
  have hh : D p (T p) ≤ D (T p) (T (T p)) := hp (mem_univ (T p))
  have hc := hcontract p (T p)
  have hd0 : D p (T p)=0 := by nlinarith [hDn p (T p)]
  refine ⟨p,hinj ?_⟩
  funext i
  have hf := hD p (T p) i
  rw [hd0,mul_zero] at hf
  exact (dist_eq_zero.mp (le_antisymm hf dist_nonneg)).symm

end FiniteMidpointFixedPoint
end

/-! The finite difference maximum principle required for local geodesic
continuation. Endpoint estimates are literal, with no convergence assumption. -/
namespace DiscreteHarmonic

lemma maximum (N : ℕ) (f : ℕ → ℝ)
    (hf : ∀ i, i+2 ≤ N → 2*f (i+1) ≤ f i+f (i+2))
    {i : ℕ} (hi : i ≤ N) : f i ≤ max (f 0) (f N) := by
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image (Finset.range (N+1)) f (by simp)
  have hjN : j ≤ N := by simpa using hj
  have hall (k : ℕ) (hk : k ≤ N) : f k ≤ f j := hm k (by simpa using hk)
  have prop (k : ℕ) : k ≤ N → f k = f j → f 0 = f j ∨ f N = f j := by
    induction k with
    | zero => exact fun _ hk => Or.inl hk
    | succ k ih =>
      intro hk he
      by_cases hl : k+1=N
      · exact Or.inr (hl ▸ he)
      · have hstep := hf k (by omega)
        have hnext := hall (k+2) (by omega)
        have hprev := hall k (by omega)
        apply ih (by omega)
        change f (k+1)=f j at he
        linarith
  rcases prop j hjN rfl with h0|hN
  · exact (hall i hi).trans (h0 ▸ le_max_left _ _)
  · exact (hall i hi).trans (hN ▸ le_max_right _ _)

lemma chord (N : ℕ) (hN : 0<N) (f : ℕ → ℝ)
    (hf : ∀ i, i+2 ≤ N → 2*f (i+1) ≤ f i+f (i+2))
    {i : ℕ} (hi : i ≤ N) :
    f i ≤ (1-(i:ℝ)/N)*f 0 + ((i:ℝ)/N)*f N := by
  let g : ℕ → ℝ := fun k => f k-((1-(k:ℝ)/N)*f 0+((k:ℝ)/N)*f N)
  have hg : ∀ k, k+2 ≤ N → 2*g (k+1) ≤ g k+g (k+2) := by
    intro k hk
    have hh := hf k hk
    have he : 2*g (k+1)-(g k+g (k+2)) = 2*f (k+1)-(f k+f (k+2)) := by
      dsimp [g]
      push_cast
      ring
    linarith
  have hh := maximum N g hg hi
  have hz : g 0=0 := by simp [g]
  have hn : g N=0 := by simp [g,ne_of_gt hN]
  rw [hz,hn,max_self] at hh
  dsimp [g] at hh
  linarith

end DiscreteHarmonic

section

/-! Actual finite local-geodesic continuation. Uniform local comparison and
compactness produce, rather than assume, stationary polygons with perturbed
endpoints, and the finite maximum principle produces their uniqueness. -/
open Metric
namespace LocalPolygonContinuation
open FiniteMidpointFixedPoint
variable {X : Type*} [MetricSpace X] [CompactSpace X]
  {r : ℝ} (hr : 0<r) (hcat : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)
  {n : ℕ} (q : Fin (n+2) → X)
  (hnear : ∀ i : Fin n, dist (q (left i)) (q (center i))<r/10 ∧
    dist (q (right i)) (q (center i))<r/10)
  (hmid : ∀ i : Fin n, q (center i)=g.midpoint (q (left i)) (q (right i)))

def Box (a b : X) : Set (Fin (n+2) → X) :=
  {p | p 0=a ∧ p (Fin.last (n+1))=b ∧ ∀ i, dist (p i) (q i)≤r/20}

omit [CompactSpace X] in
lemma box_closed (a b : X) : IsClosed (Box (r:=r) q a b) := by
  change IsClosed ({p : Fin (n+2) → X | p 0 = a} ∩
    ({p | p (Fin.last (n+1)) = b} ∩ {p | ∀ i, dist (p i) (q i) ≤ r/20}))
  apply IsClosed.inter
  · exact isClosed_eq (continuous_apply 0) continuous_const
  · apply IsClosed.inter
    · exact isClosed_eq (continuous_apply _) continuous_const
    · have hh : IsClosed (⋂ i : Fin (n+2), {p : Fin (n+2) → X | dist (p i) (q i) ≤ r/20}) :=
        isClosed_iInter (fun i => isClosed_le ((continuous_apply i).dist continuous_const) continuous_const)
      simpa only [Set.iInter_ofPred] using hh

include hr in
omit [CompactSpace X] in
lemma box_nonempty {a b : X} (ha : dist a (q 0)≤r/20)
    (hb : dist b (q (Fin.last (n+1)))≤r/20) : (Box (r:=r) q a b).Nonempty := by
  classical
  let p : Fin (n+2) → X := fun i => if i=0 then a else if i=Fin.last (n+1) then b else q i
  have hn : (Fin.last (n+1) : Fin (n+2))≠0 := by intro he; have := congrArg Fin.val he; simp at this
  refine ⟨p,by simp [p],by simp [p,hn],?_⟩
  intro i
  by_cases h0 : i=0
  · subst i; simpa [p] using ha
  by_cases hl : i=Fin.last (n+1)
  · subst i; simpa [p,hn] using hb
  simp only [p,ite_eq_right h0,ite_eq_right hl,dist_self]
  linarith

include hr hnear in
omit [CompactSpace X] in
lemma neighbors_in_ball {a b : X} (p : Box (r:=r) q a b) (i : Fin n) :
    p.val (left i) ∈ ball (q (center i)) (r/3) ∧
    p.val (right i) ∈ ball (q (center i)) (r/3) := by
  constructor
  · rw [mem_ball]
    have hh := dist_triangle (p.val (left i)) (q (left i)) (q (center i))
    have hp := p.property.2.2 (left i)
    have hq := (hnear i).1
    linarith
  · rw [mem_ball]
    have hh := dist_triangle (p.val (right i)) (q (right i)) (q (center i))
    have hp := p.property.2.2 (right i)
    have hq := (hnear i).2
    linarith

private def node {a b : X} (p : Box (r:=r) q a b) (i : Fin (n+2)) : X :=
  if h0 : i=0 then a else if hn : i=Fin.last (n+1) then b else
    g.midpoint (p.val ⟨i.val-1,by omega⟩) (p.val ⟨i.val+1,by
      have h : i.val < n+1 := by by_contra h; apply hn; apply Fin.ext; simp; omega
      omega⟩)

omit [CompactSpace X] in
private lemma node_zero {a b : X} (p : Box (r:=r) q a b) : node g q p 0=a := by simp [node]
omit [CompactSpace X] in
private lemma node_last {a b : X} (p : Box (r:=r) q a b) : node g q p (Fin.last (n+1))=b := by simp [node]
omit [CompactSpace X] in
private lemma node_center {a b : X} (p : Box (r:=r) q a b) (i : Fin n) :
    node g q p (center i)=g.midpoint (p.val (left i)) (p.val (right i)) := by
  have h0 : center i≠0 := by intro he; have := congrArg Fin.val he; simp [center] at this
  have hl : center i≠Fin.last (n+1) := by
    intro he; have hh := congrArg Fin.val he; dsimp [center] at hh; omega
  simp only [node,dite_eq_right h0,dite_eq_right hl]
  congr 2

include hr hcat hnear hmid in
omit [CompactSpace X] in
private lemma node_mem {a b : X} (ha : dist a (q 0)≤r/20)
    (hb : dist b (q (Fin.last (n+1)))≤r/20) (p : Box (r:=r) q a b) :
    node g q p ∈ Box (r:=r) q a b := by
  refine ⟨node_zero g q p,node_last g q p,fun i => ?_⟩
  by_cases h0 : i=0
  · subst i; simpa only [node_zero] using ha
  by_cases hl : i=Fin.last (n+1)
  · subst i; simpa only [node_last] using hb
  have hi0 : 0 < i.val := by by_contra hh; apply h0; apply Fin.ext; simp only [Fin.val_zero]; omega
  have hin : i.val < n+1 := by by_contra hh; apply hl; apply Fin.ext; simp; omega
  let j : Fin n := ⟨i.val-1,by omega⟩
  have he : center j=i := by apply Fin.ext; dsimp [center,j]; omega
  rw [←he,node_center,hmid j]
  have hp := neighbors_in_ball hr q hnear p j
  have hq₁ : q (left j) ∈ ball (q (center j)) (r/3) := by rw [mem_ball]; linarith [(hnear j).1]
  have hq₂ : q (right j) ∈ ball (q (center j)) (r/3) := by rw [mem_ball]; linarith [(hnear j).2]
  have hh := hcat.midpoint_lipschitz g hp.1 hp.2 hq₁ hq₂
  linarith [p.property.2.2 (left j),p.property.2.2 (right j)]

include hr hcat hnear hmid in
/-- Small endpoint perturbations have an actual midpoint-stationary polygon
in the prescribed box. Compactness is used only for a genuine finite minimum. -/
theorem exists_stationary {a b : X} (ha : dist a (q 0)≤r/20)
    (hb : dist b (q (Fin.last (n+1)))≤r/20) :
    ∃ p : Fin (n+2) → X, p ∈ Box (r:=r) q a b ∧
      ∀ i : Fin n, p (center i)=g.midpoint (p (left i)) (p (right i)) := by
  let B := Box (r:=r) q a b
  have : CompactSpace B := isCompact_iff_compactSpace.mp (box_closed q a b).isCompact
  have : Nonempty B := Set.nonempty_coe_sort.mpr (box_nonempty hr q ha hb)
  let T : B → B := fun p => ⟨node g q p,node_mem hr hcat g q hnear hmid ha hb p⟩
  have hT (i : Fin (n+2)) : Continuous (fun p : B => (T p).val i) := by
    by_cases h0 : i=0
    · subst i; simpa [T,node_zero] using (continuous_const : Continuous (fun _ : B => a))
    by_cases hn : i=Fin.last (n+1)
    · subst i; simpa [T,node_last] using (continuous_const : Continuous (fun _ : B => b))
    have hil : 0 < i.val := by by_contra hh; apply h0; apply Fin.ext; simp only [Fin.val_zero]; omega
    have hin : i.val < n+1 := by by_contra hh; apply hn; apply Fin.ext; simp; omega
    let j : Fin n := ⟨i.val-1,by omega⟩
    have he : center j=i := by apply Fin.ext; dsimp [center,j]; omega
    have hLip : LipschitzWith 1 (fun p : B => (T p).val i) := by
      apply LipschitzWith.of_dist_le_mul
      intro p s
      change dist (node g q p i) (node g q s i) ≤ _
      rw [←he,node_center,node_center]
      have hp := neighbors_in_ball hr q hnear p j
      have hs := neighbors_in_ball hr q hnear s j
      have hh := hcat.midpoint_lipschitz g hp.1 hp.2 hs.1 hs.2
      have h1 : dist (p.val (left j)) (s.val (left j))≤dist p s := dist_le_pi_dist p.val s.val _
      have h2 : dist (p.val (right j)) (s.val (right j))≤dist p s := dist_le_pi_dist p.val s.val _
      norm_num
      linarith
    exact hLip.continuous
  obtain ⟨p,hp⟩ := FiniteMidpointFixedPoint.exists_fixed n (fun p : B => p.val)
    (fun i => (continuous_apply i).comp continuous_subtypeVal) Subtype.val_injective T hT
    (fun p s => by simp [T,node_zero]) (fun p s => by simp [T,node_last])
    (fun p s i => by
      change dist (node g q p (center i)) (node g q s (center i))≤_
      rw [node_center,node_center]
      have hp := neighbors_in_ball hr q hnear p i
      have hs := neighbors_in_ball hr q hnear s i
      exact hcat.midpoint_lipschitz g hp.1 hp.2 hs.1 hs.2)
  refine ⟨p.val,p.property,fun i => ?_⟩
  have hh := congrArg (fun p : B => p.val (center i)) hp
  simpa only [T,node_center] using hh.symm

end LocalPolygonContinuation
end

section

/-! Local CAT(0) comparison globalizes once the geodesic producer has supplied
radial Busemann contraction. This is the exact small-scale CN argument; it does
not assume global CAT(0), properness, or a Cartan--Hadamard theorem. -/
open Set
variable {X : Type*} [MetricSpace X]

lemma IsSegment.reparam {γ : ℝ → X} {x y : X} (h : IsSegment γ x y)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    IsSegment (fun u => γ ((1-u)*s+u*t)) (γ s) (γ t) := by
  refine ⟨by simp,by simp,?_⟩
  intro u hu v hv
  have hm (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : (1-a)*s+a*t ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg (by linarith [ha.2]) hs.1) (mul_nonneg ha.1 ht.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hs.2),
        mul_nonneg ha.1 (sub_nonneg.mpr ht.2)]
  rw [h.2.2 _ (hm u hu) _ (hm v hv),h.2.2 s hs t ht]
  rw [show (1-u)*s+u*t-((1-v)*s+v*t)=(u-v)*(t-s) by ring,abs_mul,abs_sub_comm t s]
  ring

lemma IsSegment.dist_from_source {γ : ℝ → X} {x y : X} (h : IsSegment γ x y)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist x (γ t)=t*dist x y := by
  have hh := h.2.2 0 (by norm_num) t ht
  simpa only [h.1,zero_sub,abs_neg,abs_of_nonneg ht.1] using hh

lemma catZero_of_segment_midpoint (g : IsGeodesic X)
    (h : ∀ {γ : ℝ → X} {x y : X}, IsSegment γ x y → ∀ z : X,
      dist z (γ (1/2))^2 ≤ (dist z x^2+dist z y^2)/2-dist x y^2/4) : CATZero X := by
  intro x y
  obtain ⟨γ,hγ⟩ := g x y
  refine ⟨γ,hγ,fun z t ht => ?_⟩
  let F : ℝ → ℝ := fun s => dist z (γ s)^2-
    ((1-s)*dist z x^2+s*dist z y^2-s*(1-s)*dist x y^2)
  have hF : ContinuousOn F (Icc 0 1) := by
    apply ContinuousOn.sub
    · exact (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hγ.continuousOn)).pow 2
    · fun_prop
  have hf0 : F 0≤0 := by simp [F,hγ.1]
  have hf1 : F 1≤0 := by simp [F,hγ.2.1]
  have hm : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, F ((a+b)/2)≤(F a+F b)/2 := by
    intro a ha b hb
    have hh := h (hγ.reparam ha hb) z
    simp only [show (1-(1/2:ℝ))*a+(1/2)*b=(a+b)/2 by ring] at hh
    rw [hγ.2.2 a ha b hb,mul_pow,sq_abs] at hh
    dsimp [F]
    nlinarith
  have hh := CurvatureComparison.midpoint_nonpos hF hm hf0 hf1 t ht
  dsimp [F] at hh
  linarith

/-- Radial comparison for any two constant-speed geodesics with common start. -/
def RadialBusemann (X : Type*) [MetricSpace X] : Prop :=
  ∀ (o x y : X) (α β : ℝ → X), IsSegment α o x → IsSegment β o y →
    ∀ t ∈ Icc (0:ℝ) 1, dist (α t) (β t) ≤ t*dist x y
end

namespace CurvatureComparison
open Set
lemma local_midpoint_nonpos {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {δ : ℝ} (hδ : 0<δ)
    (hmid : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |s-t|<δ →
      f ((s+t)/2) ≤ (f s+f t)/2) (h0 : f 0≤0) (h1 : f 1≤0) :
    ∀ t ∈ Icc (0:ℝ) 1, f t≤0 := by
  intro t ht
  by_contra! hpos
  let ε := f t/2
  have he : 0<ε := by dsimp [ε]; positivity
  let g : ℝ → ℝ := fun s => f s+ε*s^2
  have hg : ContinuousOn g (Icc 0 1) :=
    hf.add ((continuous_const.mul (continuous_id.pow 2)).continuousOn)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)) hg
  have hlarge : ε<g x := by
    have hh := hm ht
    have hn : 0≤ε*t^2 := mul_nonneg he.le (sq_nonneg t)
    dsimp [g,ε] at *
    linarith
  have hx0 : 0<x := by
    by_contra hh
    have heq : x=0 := le_antisymm (not_lt.mp hh) hx.1
    subst x
    simp only [g,zero_pow (by decide : 2≠0),mul_zero,add_zero] at hlarge
    linarith
  have hx1 : x<1 := by
    by_contra hh
    have heq : x=1 := le_antisymm hx.2 (not_lt.mp hh)
    subst x
    simp only [g,one_pow,mul_one] at hlarge
    linarith
  let r := min (min x (1-x)) δ/4
  have hr : 0<r := by dsimp [r]; exact div_pos (lt_min (lt_min hx0 (sub_pos.mpr hx1)) hδ) (by norm_num)
  have hrx : r≤x := by
    have hh := (min_le_left (min x (1-x)) δ).trans (min_le_left x (1-x))
    dsimp [r]; linarith
  have hr1 : r≤1-x := by
    have hh := (min_le_left (min x (1-x)) δ).trans (min_le_right x (1-x))
    dsimp [r]; linarith
  have hrδ : 2*r<δ := by have hh := min_le_right (min x (1-x)) δ; dsimp [r]; linarith
  have hl : x-r ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hu : x+r ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have ha : |(x-r)-(x+r)|<δ := by rw [show (x-r)-(x+r)=-(2*r) by ring,abs_neg,abs_of_pos (by positivity)]; exact hrδ
  have hcv := hmid (x-r) hl (x+r) hu ha
  rw [show ((x-r)+(x+r))/2=x by ring] at hcv
  have hml := hm hl
  have hmu := hm hu
  have hp : 0<ε*r^2 := mul_pos he (sq_pos_of_pos hr)
  dsimp [g] at hml hmu
  nlinarith

lemma local_midpoint_chord {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {δ : ℝ} (hδ : 0<δ)
    (hmid : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |s-t|<δ →
      f ((s+t)/2)≤(f s+f t)/2) :
    ∀ t ∈ Icc (0:ℝ) 1, f t≤(1-t)*f 0+t*f 1 := by
  let g : ℝ → ℝ := fun t => f t-((1-t)*f 0+t*f 1)
  have hg : ContinuousOn g (Icc 0 1) := hf.sub (by fun_prop)
  have hm : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |s-t|<δ →
      g ((s+t)/2)≤(g s+g t)/2 := by
    intro s hs t ht hst
    have hh := hmid s hs t ht hst
    dsimp [g]
    linarith
  intro t ht
  have hh := local_midpoint_nonpos hg hδ hm (by simp [g]) (by simp [g]) t ht
  dsimp [g] at hh
  linarith
end CurvatureComparison

section

/-! Constant-speed local geodesics and their genuine nearby uniqueness.
No covering, global comparison, or globalization conclusion is assumed. -/
open Set Metric
variable {X : Type*} [MetricSpace X]

/-- A uniformly locally constant-speed geodesic on the unit interval. -/
structure IsLocalSegment (γ : ℝ → X) (L : ℝ) : Prop where
  nonneg : 0≤L
  continuousOn : ContinuousOn γ (Icc 0 1)
  local_dist : ∃ ε : ℝ, 0<ε ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    |s-t|<ε → dist (γ s) (γ t)=|s-t| *L

lemma IsSegment.isLocalSegment {γ : ℝ → X} {a b : X} (h : IsSegment γ a b) :
    IsLocalSegment γ (dist a b) :=
  ⟨dist_nonneg,h.continuousOn,1,by norm_num,fun s hs t ht _ => h.2.2 s hs t ht⟩

lemma UniformLocalCATZero.eq_midpoint_of_dist {r : ℝ} (h : UniformLocalCATZero (X:=X) r)
    (g : IsGeodesic X) {o a b p : X}
    (ha : a ∈ ball o (r/3)) (hb : b ∈ ball o (r/3)) (hp : p ∈ ball o (r/3))
    (hpa : dist a p=dist a b/2) (hpb : dist p b=dist a b/2) : p=g.midpoint a b := by
  have hr : 0<r := by rw [mem_ball] at ha; linarith [dist_nonneg (x:=a) (y:=o)]
  obtain ⟨U,hU,hcat⟩ := h o
  have sub : ball o (r/3) ⊆ U := (ball_subset_ball (by linarith)).trans hU
  have he : (⟨p,sub hp⟩ : U)=CATZero.mid hcat ⟨a,sub ha⟩ ⟨b,sub hb⟩ := by
    apply CATZero.eq_segment_of_dist hcat (by norm_num : (1/2:ℝ) ∈ Icc 0 1)
    · change dist a p=(1/2)*dist a b
      rw [hpa]; ring
    · change dist p b=(1-1/2)*dist a b
      rw [hpb]; ring
  have hm := midpoint_eq_subtype hcat g (sub ha) (sub hb) (hU (g.midpoint_mem_ball ha hb))
  exact congrArg Subtype.val (he.trans hm.symm)

lemma IsLocalSegment.close_chord {α β : ℝ → X} {A B r : ℝ}
    (hα : IsLocalSegment α A) (hβ : IsLocalSegment β B)
    (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)
    (hclose : ∀ t ∈ Icc (0:ℝ) 1, dist (α t) (β t)<r/10) :
    ∀ t ∈ Icc (0:ℝ) 1, dist (α t) (β t)≤
      (1-t)*dist (α 0) (β 0)+t*dist (α 1) (β 1) := by
  obtain ⟨εa,hea,hda⟩ := hα.local_dist
  obtain ⟨εb,heb,hdb⟩ := hβ.local_dist
  let R := 1+A+B
  have hR : 0<R := by dsimp [R]; linarith [hα.nonneg,hβ.nonneg]
  let δ := min εa (min εb (r/(20*R)))
  have hδ : 0<δ := lt_min hea (lt_min heb (div_pos hr (by positivity)))
  apply CurvatureComparison.local_midpoint_chord (continuous_dist.comp_continuousOn (hα.continuousOn.prodMk hβ.continuousOn)) hδ
  intro s hs t ht hst
  let m := (s+t)/2
  have hm : m ∈ Icc (0:ℝ) 1 := ⟨by dsimp [m]; linarith [hs.1,ht.1],by dsimp [m]; linarith [hs.2,ht.2]⟩
  have hsm : |s-m|=|s-t|/2 := by rw [show s-m=(s-t)/2 by dsimp [m]; ring,abs_div]; norm_num
  have hmt : |m-t|=|s-t|/2 := by rw [show m-t=(s-t)/2 by dsimp [m]; ring,abs_div]; norm_num
  have hsta : |s-t|<εa := hst.trans_le (min_le_left _ _)
  have hstb : |s-t|<εb := hst.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hstr : |s-t| *R<r/20 := by
    have hh := hst.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (lt_div_iff₀ (by positivity : 0<20*R)).mp hh
    linarith
  have haa : |s-t| *A<r/20 := by
    have he : A≤R := by dsimp [R]; linarith [hβ.nonneg]
    nlinarith [mul_le_mul_of_nonneg_left he (abs_nonneg (s-t))]
  have hbb : |s-t| *B<r/20 := by
    have he : B≤R := by dsimp [R]; linarith [hα.nonneg]
    nlinarith [mul_le_mul_of_nonneg_left he (abs_nonneg (s-t))]
  have ha₁ : dist (α s) (α m)=|s-t|/2*A := by
    rw [hda s hs m hm (by rw [hsm]; linarith [abs_nonneg (s-t)]),hsm]
  have ha₂ : dist (α m) (α t)=|s-t|/2*A := by
    rw [hda m hm t ht (by rw [hmt]; linarith [abs_nonneg (s-t)]),hmt]
  have hb₁ : dist (β s) (β m)=|s-t|/2*B := by
    rw [hdb s hs m hm (by rw [hsm]; linarith [abs_nonneg (s-t)]),hsm]
  have hb₂ : dist (β m) (β t)=|s-t|/2*B := by
    rw [hdb m hm t ht (by rw [hmt]; linarith [abs_nonneg (s-t)]),hmt]
  have has : α s ∈ ball (α m) (r/3) := by rw [mem_ball,ha₁]; nlinarith [mul_nonneg (abs_nonneg (s-t)) hα.nonneg]
  have hat : α t ∈ ball (α m) (r/3) := by rw [mem_ball,dist_comm,ha₂]; nlinarith [mul_nonneg (abs_nonneg (s-t)) hα.nonneg]
  have hbs : β s ∈ ball (α m) (r/3) := by
    rw [mem_ball]
    have hh := dist_triangle (β s) (β m) (α m)
    rw [hb₁,dist_comm (β m) (α m)] at hh
    nlinarith [hclose m hm,mul_nonneg (abs_nonneg (s-t)) hβ.nonneg]
  have hbt : β t ∈ ball (α m) (r/3) := by
    rw [mem_ball]
    have hh := dist_triangle (β t) (β m) (α m)
    rw [dist_comm (β t) (β m),hb₂,dist_comm (β m) (α m)] at hh
    nlinarith [hclose m hm,mul_nonneg (abs_nonneg (s-t)) hβ.nonneg]
  have ham : α m ∈ ball (α m) (r/3) := mem_ball_self (by positivity)
  have hbm : β m ∈ ball (α m) (r/3) := by rw [mem_ball,dist_comm]; linarith [hclose m hm]
  have hemα : α m=g.midpoint (α s) (α t) := hc.eq_midpoint_of_dist g has hat ham
    (by rw [ha₁,hda s hs t ht hsta]; ring) (by rw [ha₂,hda s hs t ht hsta]; ring)
  have hemβ : β m=g.midpoint (β s) (β t) := hc.eq_midpoint_of_dist g hbs hbt hbm
    (by rw [hb₁,hdb s hs t ht hstb]; ring) (by rw [hb₂,hdb s hs t ht hstb]; ring)
  change dist (α m) (β m)≤_
  rw [hemα,hemβ]
  exact hc.midpoint_lipschitz g has hat hbs hbt

lemma IsLocalSegment.close_unique {α β : ℝ → X} {A B r : ℝ}
    (hα : IsLocalSegment α A) (hβ : IsLocalSegment β B)
    (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)
    (hclose : ∀ t ∈ Icc (0:ℝ) 1, dist (α t) (β t)<r/10)
    (h0 : α 0=β 0) (h1 : α 1=β 1) : Set.EqOn α β (Icc 0 1) := by
  intro t ht
  have hh := hα.close_chord hβ hr hc g hclose t ht
  rw [h0,h1,dist_self,dist_self,mul_zero,mul_zero,add_zero] at hh
  exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)

end

/-! Literal equal-time interpolation of finite geodesic polygons. -/
open Set Metric
namespace SegmentChain
variable {X : Type*} [MetricSpace X] {N : ℕ} (hN : 0 < N)

include hN

lemma interval_cover {t : ℝ} (ht : t ∈ Icc (0:ℝ) N) :
    ∃ i : Fin N, t ∈ Icc (i:ℝ) ((i:ℝ)+1) := by
  by_cases hl : t < (N:ℝ)
  · have hi : ⌊t⌋₊ < N := by
      have hh := Nat.floor_le ht.1
      exact_mod_cast lt_of_le_of_lt hh hl
    exact ⟨⟨⌊t⌋₊,hi⟩,Nat.floor_le ht.1,(Nat.lt_floor_add_one t).le⟩
  · have he : t=(N:ℝ) := le_antisymm ht.2 (not_lt.mp hl)
    have hi : N-1 < N := by omega
    refine ⟨⟨N-1,hi⟩,?_⟩
    have hn : ((N-1:ℕ):ℝ)+1=N := by exact_mod_cast (show N-1+1=N by omega)
    change (N-1:ℕ) ≤ t ∧ t ≤ (N-1:ℕ)+1
    rw [he]
    constructor  <;>  linarith

lemma interval_union : (⋃ i : Fin N, Icc (i:ℝ) ((i:ℝ)+1))=Icc (0:ℝ) N := by
  ext t
  constructor
  · intro ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    have h0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
    have h1 : (i:ℝ)+1 ≤ N := by exact_mod_cast (show i.val+1 ≤ N from i.isLt)
    exact ⟨le_trans h0 hi.1,le_trans hi.2 h1⟩
  · intro ht
    obtain ⟨i,hi⟩ := interval_cover hN ht
    exact mem_iUnion.mpr ⟨i,hi⟩

variable (p : ℕ → X) (γ : ℕ → ℝ → X)
  (hg : ∀ i, i < N → IsSegment (γ i) (p i) (p (i+1)))

def cell (t : ℝ) (ht : t ∈ Icc (0:ℝ) N) : Fin N := (interval_cover hN ht).choose
private lemma cell_mem (t : ℝ) (ht : t ∈ Icc (0:ℝ) N) :
    t ∈ Icc ((cell hN t ht):ℝ) ((cell hN t ht:ℝ)+1) := (interval_cover hN ht).choose_spec

def curve (t : ℝ) : X :=
  if ht : t ∈ Icc (0:ℝ) N then γ (cell hN t ht) (t-(cell hN t ht:ℝ)) else p 0

include hg

omit hN in
lemma compatible (i j : Fin N) {t : ℝ}
    (hi : t ∈ Icc (i:ℝ) ((i:ℝ)+1)) (hj : t ∈ Icc (j:ℝ) ((j:ℝ)+1)) :
    γ i (t-(i:ℝ))=γ j (t-(j:ℝ)) := by
  rcases lt_trichotomy i.val j.val with hlt|he|hgt
  · have hle : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i.val+1 ≤ j.val from hlt)
    have ht : t=(j:ℝ) := by linarith [hi.2,hj.1]
    have hei : (j:ℝ)=(i:ℝ)+1 := by linarith [hi.2,hj.1]
    have heij : j.val=i.val+1 := by exact_mod_cast hei
    rw [ht,sub_self,(hg j j.isLt).1,hei,show (i:ℝ)+1-(i:ℝ)=1 by ring,(hg i i.isLt).2.1,heij]
  · have he' : i=j := Fin.ext he
    rw [he']
  · have hle : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j.val+1 ≤ i.val from hgt)
    have ht : t=(i:ℝ) := by linarith [hj.2,hi.1]
    have hej : (i:ℝ)=(j:ℝ)+1 := by linarith [hj.2,hi.1]
    have heji : i.val=j.val+1 := by exact_mod_cast hej
    rw [ht,sub_self,(hg i i.isLt).1,hej,show (j:ℝ)+1-(j:ℝ)=1 by ring,(hg j j.isLt).2.1,heji]

lemma curve_eq (i : Fin N) {t : ℝ} (hi : t ∈ Icc (i:ℝ) ((i:ℝ)+1)) :
    curve hN p γ t=γ i (t-(i:ℝ)) := by
  have ht : t ∈ Icc (0:ℝ) N := by
    rw [←interval_union hN]
    exact mem_iUnion.mpr ⟨i,hi⟩
  rw [curve,dite_eq_left ht]
  exact compatible p γ hg (cell hN t ht) i (cell_mem hN t ht) hi

lemma curve_continuousOn : ContinuousOn (curve hN p γ) (Icc (0:ℝ) N) := by
  rw [←interval_union hN]
  apply (locallyFinite_of_finite (fun i : Fin N =>  Icc (i:ℝ) ((i:ℝ)+1))).continuousOn_iUnion
    (fun _ =>  isClosed_Icc)
  intro i
  have hh : ContinuousOn (fun t : ℝ =>  γ i (t-(i:ℝ))) (Icc (i:ℝ) ((i:ℝ)+1)) :=
    (hg i i.isLt).continuousOn.comp (continuous_id.sub continuous_const).continuousOn
      (fun t ht =>  ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  apply hh.congr
  intro t ht
  exact curve_eq hN p γ hg i ht

lemma curve_zero : curve hN p γ 0=p 0 := by
  let i : Fin N := ⟨0,hN⟩
  rw [curve_eq hN p γ hg i (by simp [i])]
  simpa [i] using (hg 0 hN).1

lemma curve_last : curve hN p γ N=p N := by
  let i : Fin N := ⟨N-1,by omega⟩
  have he : (N-1:ℕ)+1=N := by omega
  have her : ((N-1:ℕ):ℝ)+1=N := by exact_mod_cast he
  have hi : (N:ℝ) ∈ Icc (i:ℝ) ((i:ℝ)+1) := by change (N-1:ℕ) ≤ (N:ℝ) ∧ (N:ℝ) ≤ (N-1:ℕ)+1; constructor  <;>  linarith
  rw [curve_eq hN p γ hg i hi]
  have harg : (N:ℝ)-(i:ℝ)=1 := by dsimp [i]; linarith
  rw [harg,(hg i i.isLt).2.1]
  exact congrArg p he

lemma curve_node (j : ℕ) (hj : j ≤ N) : curve hN p γ j=p j := by
  by_cases hlt : j < N
  · let i : Fin N := ⟨j,hlt⟩
    rw [curve_eq hN p γ hg i (by simp [i])]
    simpa [i] using (hg j hlt).1
  · have he : j=N := by omega
    rw [he,curve_last hN p γ hg]

/-- The literal interpolation on the unit interval. -/
def unitCurve (t : ℝ) : X := curve hN p γ ((N:ℝ)*t)

lemma unitCurve_continuousOn : ContinuousOn (unitCurve hN p γ) (Icc (0:ℝ) 1) := by
  apply (curve_continuousOn hN p γ hg).comp (continuous_const.mul continuous_id).continuousOn
  intro t ht
  change 0 ≤ (N:ℝ)*t ∧ (N:ℝ)*t ≤ N
  exact ⟨mul_nonneg (Nat.cast_nonneg _) ht.1,by nlinarith [(Nat.cast_pos.mpr hN : (0:ℝ) < N),ht.2]⟩

lemma unitCurve_zero : unitCurve hN p γ 0=p 0 := by simpa [unitCurve] using curve_zero hN p γ hg
lemma unitCurve_one : unitCurve hN p γ 1=p N := by simpa [unitCurve] using curve_last hN p γ hg

end SegmentChain
end OAI.HyperbolicObstruction
