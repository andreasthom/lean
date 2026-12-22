/-
Adapted from OpenAI, A hyperbolic group with no geometric CAT(0) action, Apache-2.0.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Geometry/HyperbolicGroups
Selected and ported to Lean 4.37.0 from LocalGeodesicTopology,
LocalGeodesicRebase,
LocalGeodesicLength,
LocalGeodesicDistance,
ShortSegmentLift.
-/
module
public import NonSofic.OpenAI.Cover

@[expose] public section

/-! ## LocalGeodesicTopology -/
namespace OAI

section

noncomputable section
open Set Metric
open scoped unitInterval Topology
namespace HyperbolicObstruction
variable {E X : Type*} [MetricSpace E] [MetricSpace X]

lemma UniformMetricCoverData.small_ball_pathConnected {p : E → X} {r : ℝ}
    (h : UniformMetricCoverData p r) (g : IsGeodesic X)
    (a : E) {ε : ℝ} (hε : 0<ε) (hεr : ε<r/4) : IsPathConnected (ball a ε) := by
  refine ⟨a,mem_ball_self hε,?_⟩
  intro b hb
  have hab : dist a b<ε := by simpa [mem_ball,dist_comm] using hb
  have hpab : dist (p a) (p b)=dist a b := h.local_dist a b (by linarith [h.positive])
  let γ:=g.segment (p a) (p b)
  have hγ:=g.segment_spec (p a) (p b)
  have hm (t : I) : γ t ∈ ball (p a) (r/4) := by
    rw [mem_ball,dist_comm,hγ.dist_from_source t.property,hpab]
    have hh : (t:ℝ)*dist a b≤dist a b := by nlinarith [t.property.2,dist_nonneg (x:=a) (y:=b)]
    exact hh.trans_lt (hab.trans hεr)
  let f : I → E := fun t => (h.out (p a) ⟨a,rfl⟩ ⟨γ t,hm t⟩).val
  have hf : Continuous f := continuous_subtypeVal.comp ((h.out_isometry (p a) ⟨a,rfl⟩).continuous.comp
    ((continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn).subtype_mk hm))
  have hd (t : I) : dist (f t) a=(t:ℝ)*dist a b := by
    rw [show dist (f t) a=dist (γ t) (p a) from h.out_dist _ _ _,dist_comm,hγ.dist_from_source t.property,hpab]
  have h0 : f 0=a := by apply dist_eq_zero.mp; rw [hd]; simp
  have h1 : f 1=b := by
    apply h.nearby_unique
    · have hh:=dist_triangle (f 1) a b
      rw [hd] at hh
      norm_num at hh
      linarith [h.positive]
    · exact (h.out_proj _ _ _).trans hγ.2.1
  refine ⟨⟨⟨f,hf⟩,h0,h1⟩,fun t => ?_⟩
  change dist (f t) a<ε
  rw [hd]
  nlinarith [t.property.2,dist_nonneg (x:=a) (y:=b)]

lemma UniformMetricCoverData.locallyPathConnected {p : E → X} {r : ℝ}
    (h : UniformMetricCoverData p r) (g : IsGeodesic X) : LocallyPathConnectedSpace E := by
  apply LocallyPathConnectedSpace.of_bases (p:=fun _ ε => 0<ε ∧ ε<r/4) (s:=fun a ε => ball a ε)
  · intro a
    apply Metric.nhds_basis_ball.to_hasBasis
    · intro ε hε
      refine ⟨min ε (r/8),⟨lt_min hε (by linarith [h.positive]),?_⟩,ball_subset_ball (min_le_left _ _)⟩
      exact (min_le_right _ _).trans_lt (by linarith [h.positive])
    · intro ε hε
      exact ⟨ε,hε.1,Subset.rfl⟩
  · intro a ε hε
    exact h.small_ball_pathConnected g a hε.1 hε.2

namespace LocalGeodesic
variable [CompactSpace X] {o : X} {r : ℝ} (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)

include hr hc g in
lemma locallyPathConnected : LocallyPathConnectedSpace (LocalGeodesic o) :=
  (coverData hr hc g).locallyPathConnected g

/-- The actual unique lift between based local-geodesic covers. -/
def rebaseMap (a : LocalGeodesic o) : C(LocalGeodesic (endpoint a),LocalGeodesic o) := by
  letI := locallyPathConnected (o:=endpoint a) hr hc g
  exact ((isCoveringMap (o:=o) hr hc g).existsUnique_continuousMap_lifts
    ⟨endpoint,endpoint_continuous⟩ (constant (endpoint a)) a rfl).choose

lemma rebaseMap_start (a : LocalGeodesic o) : rebaseMap hr hc g a (constant (endpoint a))=a := by
  let := locallyPathConnected (o:=endpoint a) hr hc g
  exact ((isCoveringMap (o:=o) hr hc g).existsUnique_continuousMap_lifts
    ⟨endpoint,endpoint_continuous⟩ (constant (endpoint a)) a rfl).choose_spec.1.1
lemma rebaseMap_endpoint (a : LocalGeodesic o) (b : LocalGeodesic (endpoint a)) :
    endpoint (rebaseMap hr hc g a b)=endpoint b := by
  let := locallyPathConnected (o:=endpoint a) hr hc g
  exact congrFun (((isCoveringMap (o:=o) hr hc g).existsUnique_continuousMap_lifts
    ⟨endpoint,endpoint_continuous⟩ (constant (endpoint a)) a rfl).choose_spec.1.2) b

end LocalGeodesic
end HyperbolicObstruction
end
end

end OAI

/-! ## LocalGeodesicRebase -/
namespace OAI

section

noncomputable section
open Set Metric
open scoped unitInterval Topology
namespace HyperbolicObstruction.LocalGeodesic
variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable {r : ℝ} (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)
variable {o q : X}

def basedLift (a : LocalGeodesic o) (b : LocalGeodesic q) (he : endpoint b=endpoint a) :
    C(LocalGeodesic o,LocalGeodesic q) := by
  letI := locallyPathConnected (o:=o) hr hc g
  exact ((isCoveringMap (o:=q) hr hc g).existsUnique_continuousMap_lifts
    ⟨endpoint,endpoint_continuous⟩ a b he).choose

lemma basedLift_start (a : LocalGeodesic o) (b : LocalGeodesic q) (he : endpoint b=endpoint a) :
    basedLift hr hc g a b he a=b := by
  let := locallyPathConnected (o:=o) hr hc g
  exact ((isCoveringMap (o:=q) hr hc g).existsUnique_continuousMap_lifts
    ⟨endpoint,endpoint_continuous⟩ a b he).choose_spec.1.1

lemma basedLift_endpoint (a : LocalGeodesic o) (b : LocalGeodesic q) (he : endpoint b=endpoint a)
    (z : LocalGeodesic o) : endpoint (basedLift hr hc g a b he z)=endpoint z := by
  let := locallyPathConnected (o:=o) hr hc g
  exact congrFun (((isCoveringMap (o:=q) hr hc g).existsUnique_continuousMap_lifts
    ⟨endpoint,endpoint_continuous⟩ a b he).choose_spec.1.2) z

lemma basedLift_inv (a : LocalGeodesic o) (b : LocalGeodesic q) (he : endpoint b=endpoint a)
    (z : LocalGeodesic o) :
    basedLift hr hc g b a he.symm (basedLift hr hc g a b he z)=z := by
  have hh := (isCoveringMap (o:=o) hr hc g).eq_of_comp_eq
    ((basedLift hr hc g b a he.symm).continuous.comp (basedLift hr hc g a b he).continuous)
    continuous_id (by funext w; simp only [Function.comp_apply,basedLift_endpoint,id_eq]) a
    (by rw [Function.comp_apply,basedLift_start,basedLift_start]; rfl)
  exact congrFun hh z

/-- Re-basing changes the genuine local-geodesic model by a covering isomorphism. -/
def basedHomeomorph (a : LocalGeodesic o) (b : LocalGeodesic q) (he : endpoint b=endpoint a) :
    LocalGeodesic o ≃ₜ LocalGeodesic q where
  toFun := basedLift hr hc g a b he
  invFun := basedLift hr hc g b a he.symm
  left_inv := basedLift_inv hr hc g a b he
  right_inv := basedLift_inv hr hc g b a he.symm
  continuous_toFun := (basedLift hr hc g a b he).continuous
  continuous_invFun := (basedLift hr hc g b a he.symm).continuous

def rebase (a : LocalGeodesic o) : LocalGeodesic (endpoint a) ≃ₜ LocalGeodesic o :=
  basedHomeomorph hr hc g (constant (endpoint a)) a rfl

@[simp] lemma rebase_start (a : LocalGeodesic o) : rebase hr hc g a (constant (endpoint a))=a :=
  basedLift_start hr hc g _ _ _
@[simp] lemma rebase_endpoint (a : LocalGeodesic o) (b : LocalGeodesic (endpoint a)) :
    endpoint (rebase hr hc g a b)=endpoint b := basedLift_endpoint hr hc g _ _ _ _
@[simp] lemma rebase_symm_endpoint (a b : LocalGeodesic o) :
    endpoint ((rebase hr hc g a).symm b)=endpoint b := basedLift_endpoint hr hc g _ _ _ _
@[simp] lemma rebase_symm_self (a : LocalGeodesic o) : (rebase hr hc g a).symm a=constant (endpoint a) :=
  (Homeomorph.symm_apply_eq _).mpr (rebase_start hr hc g a).symm

end HyperbolicObstruction.LocalGeodesic
end
end

end OAI

/-! ## LocalGeodesicLength -/
namespace OAI

section

noncomputable section
open Set Metric
open scoped unitInterval Topology
namespace HyperbolicObstruction
variable {X : Type*} [MetricSpace X]

lemma local_dist_le_global {γ : ℝ → X} {L ε : ℝ} (hε : 0<ε)
    (hlocal : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |s-t|<ε → dist (γ s) (γ t)≤|s-t| *L)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (γ s) (γ t) ≤ |s-t| *L := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
  have hn : 0<N := by
    by_contra hh
    have hz : N=0 := by omega
    rw [hz,Nat.cast_zero] at hN
    exact (not_lt_of_ge (by positivity : 0≤2/ε)) hN
  have hn' : (0:ℝ)<N := Nat.cast_pos.mpr hn
  have he : 2/(N:ℝ)<ε := by
    have := (div_lt_iff₀ hε).mp hN
    exact (div_lt_iff₀ hn').mpr (by nlinarith)
  let q : ℕ → ℝ := fun i => (1-(i:ℝ)/N)*s+((i:ℝ)/N)*t
  have hq (i : ℕ) (hi : i≤N) : q i ∈ Icc (0:ℝ) 1 := by
    have hi0 : 0≤(i:ℝ)/N := by positivity
    have hi1 : (i:ℝ)/N≤1 := (div_le_one hn').mpr (by exact_mod_cast hi)
    dsimp [q]
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hi1) hs.1) (mul_nonneg hi0 ht.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hi1) (sub_nonneg.mpr hs.2),
        mul_nonneg hi0 (sub_nonneg.mpr ht.2)]
  have hd (i : ℕ) : |q i-q (i+1)|=|s-t|/(N:ℝ) := by
    dsimp [q]
    push_cast
    rw [show (1-(i:ℝ)/N)*s+((i:ℝ)/N)*t-
      ((1-((i:ℝ)+1)/N)*s+(((i:ℝ)+1)/N)*t)=(s-t)/N by ring,abs_div,abs_of_pos hn']
  have hst : |s-t|≤1 := abs_le.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩
  have hb : |s-t|/(N:ℝ)<ε := (div_le_div_of_nonneg_right hst hn'.le).trans_lt ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤2) hn'.le).trans_lt he)
  have hh := dist_le_range_sum_of_dist_le (f:=fun i => γ (q i)) (n:=N)
    (d:=fun _ => |s-t|/(N:ℝ)*L) (fun {i} hi =>
      by simpa only [hd] using hlocal _ (hq i (by omega)) _ (hq (i+1) (by omega)) (by rw [hd]; exact hb))
  have hq0 : q 0=s := by simp [q]
  have hqN : q N=t := by simp [q,ne_of_gt hn']
  rw [hq0,hqN,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  have heq : (N:ℝ)*(|s-t|/(N:ℝ)*L)=|s-t| *L := by field_simp
  simpa only [heq] using hh

namespace LocalGeodesic
variable {o : X} {r : ℝ} (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)

include hr hc g

lemma close_length {a b : LocalGeodesic o} (hab : dist a b<r/10) :
    |a.length-b.length|≤dist (endpoint a) (endpoint b) := by
  suffices hh : |a.length-b.length|≤dist (extend a.val 1) (extend b.val 1) by
    simpa only [extend_one,endpoint] using hh
  apply a.localSegment.close_length b.localSegment hr hc g
  · intro t ht
    rw [extend_mem _ ht,extend_mem _ ht]
    exact (ContinuousMap.dist_apply_le_dist (⟨t,ht⟩:I)).trans_lt hab
  · simp only [extend_zero,a.start,b.start]

lemma length_continuous : Continuous (@length X _ o) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨min (r/10) ε,lt_min (by positivity) hε,fun b hb => ?_⟩
  rw [Real.dist_eq]
  exact ((close_length hr hc g (lt_min_iff.mp hb).1).trans
    (by simpa using endpoint_lipschitz.dist_le_mul b a)).trans_lt (lt_min_iff.mp hb).2

lemma length_variation {α : ℝ → X} {A : ℝ} (hα : IsLocalSegment α A)
    (ρ : C(I,LocalGeodesic o)) (hp : ∀ t : I, endpoint (ρ t)=α t) (s t : I) :
    |(ρ s).length-(ρ t).length|≤|(s:ℝ)-t| *A := by
  obtain ⟨ε,hε,he⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous ρ.continuous) (r/10) (by positivity)
  have hh := @local_dist_le_global ℝ _ (fun u => (ρ (projIcc 0 1 zero_le_one u)).length) A ε hε
    (by intro u hu v hv huv
        rw [projIcc_of_mem zero_le_one hu,projIcc_of_mem zero_le_one hv,Real.dist_eq]
        apply (close_length hr hc g (he (by simpa [Subtype.dist_eq,Real.dist_eq] using huv))).trans
        rw [hp,hp]
        exact hα.dist_le hu hv) (s:=s) (t:=t) s.property t.property
  simpa only [projIcc_of_mem zero_le_one s.property,projIcc_of_mem zero_le_one t.property,Real.dist_eq] using hh

end LocalGeodesic
end HyperbolicObstruction
end
end

end OAI

/-! ## LocalGeodesicDistance -/
namespace OAI

section

noncomputable section
open Set Metric
open scoped unitInterval Topology
namespace HyperbolicObstruction.LocalGeodesic
variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable {r : ℝ} (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)
variable {o : X}

omit [CompactSpace X] in
@[simp] lemma constant_length (x : X) : (constant x).length=0 := ofReal_length _ _

omit [CompactSpace X] in
lemma eq_constant_of_length_zero {a : LocalGeodesic o} (ha : a.length=0) : a=constant o := by
  ext t
  have hh:=a.localSegment.dist_le t.property (show (0:ℝ) ∈ Icc 0 1 by norm_num)
  simp only [extend_coe,extend_zero,a.start,ha,mul_zero] at hh
  exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)

def joining (a b : LocalGeodesic o) : C(I,LocalGeodesic o) :=
  ⟨fun t => rebase hr hc g a (initial t ((rebase hr hc g a).symm b)),
    (rebase hr hc g a).continuous.comp (prefix_continuous.comp (continuous_id.prodMk continuous_const))⟩

@[simp] lemma joining_zero (a b : LocalGeodesic o) : joining hr hc g a b 0=a := by
  simp [joining]
@[simp] lemma joining_one (a b : LocalGeodesic o) : joining hr hc g a b 1=b := by
  simp [joining]
@[simp] lemma joining_endpoint (a b : LocalGeodesic o) (t : I) :
    endpoint (joining hr hc g a b t)=((rebase hr hc g a).symm b) t := by
  simp [joining]

def intrinsicDist (a b : LocalGeodesic o) : ℝ := ((rebase hr hc g a).symm b).length
lemma intrinsicDist_nonneg (a b : LocalGeodesic o) : 0≤ intrinsicDist hr hc g a b := length_nonneg _
@[simp] lemma intrinsicDist_self (a : LocalGeodesic o) : intrinsicDist hr hc g a a=0 := by simp [intrinsicDist]
lemma intrinsicDist_eq_zero {a b : LocalGeodesic o} (h : intrinsicDist hr hc g a b=0) : a=b := by
  have hh := eq_constant_of_length_zero h
  have hh' := congrArg (rebase hr hc g a) hh
  simpa using hh'.symm

lemma intrinsicDist_variation (x a b : LocalGeodesic o) :
    |intrinsicDist hr hc g x a-intrinsicDist hr hc g x b|≤ intrinsicDist hr hc g a b := by
  let c := (rebase hr hc g a).symm b
  let ρ : C(I,LocalGeodesic (endpoint x)) := (⟨(rebase hr hc g x).symm,(rebase hr hc g x).symm.continuous⟩ : C(_, _)).comp (joining hr hc g a b)
  have hh := length_variation hr hc g c.localSegment ρ
    (fun t => by simp [ρ,c]) 0 1
  simpa [ρ,intrinsicDist,c] using hh

lemma intrinsicDist_comm (a b : LocalGeodesic o) : intrinsicDist hr hc g a b=intrinsicDist hr hc g b a := by
  apply le_antisymm
  · have hh := intrinsicDist_variation hr hc g a b a
    simpa [abs_of_nonneg (intrinsicDist_nonneg hr hc g a b)] using hh
  · have hh := intrinsicDist_variation hr hc g b a b
    simpa [abs_of_nonneg (intrinsicDist_nonneg hr hc g b a)] using hh
lemma intrinsicDist_triangle (a b c : LocalGeodesic o) :
    intrinsicDist hr hc g a c≤ intrinsicDist hr hc g a b+intrinsicDist hr hc g b c := by
  have hh := intrinsicDist_variation hr hc g a c b
  rw [intrinsicDist_comm hr hc g c b] at hh
  have hle := (abs_le.mp hh).2
  linarith

lemma ordinary_dist_le_intrinsic (a b : LocalGeodesic o) : dist a b≤ intrinsicDist hr hc g a b := by
  let c := (rebase hr hc g a).symm b
  let ρ := joining hr hc g a b
  obtain ⟨ε,hε,he⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous ρ.continuous) (r/10) (by positivity)
  have hh := @local_dist_le_global (LocalGeodesic o) _ (fun u => ρ (projIcc 0 1 zero_le_one u)) c.length ε hε
    (by intro u hu v hv huv
        rw [projIcc_of_mem zero_le_one hu,projIcc_of_mem zero_le_one hv]
        rw [←close_isometry hr hc g (he (by simpa [Subtype.dist_eq,Real.dist_eq] using huv))]
        simp only [ρ,joining_endpoint]
        have hh:=c.localSegment.dist_le hu hv
        simpa only [extend_mem _ hu,extend_mem _ hv] using hh)
    (s:=0) (t:=1) (by norm_num) (by norm_num)
  simpa [ρ,c,intrinsicDist] using hh

end HyperbolicObstruction.LocalGeodesic
end
end

end OAI

/-! ## ShortSegmentLift -/
namespace OAI

section

noncomputable section
open Set Metric
open scoped unitInterval Topology
namespace HyperbolicObstruction
variable {E X : Type*} [MetricSpace E] [MetricSpace X]

lemma UniformMetricCoverData.shortSegmentLift {p : E → X} {r : ℝ}
    (h : UniformMetricCoverData p r) (g : IsGeodesic X)
    {a b : E} (hab : dist a b<r/4) :
    ∃ ρ : C(I,E), ρ 0=a ∧ ρ 1=b ∧ ∀ t : I, p (ρ t)=g.segment (p a) (p b) t := by
  have hpab : dist (p a) (p b)=dist a b := h.local_dist a b (by linarith [h.positive])
  let γ:=g.segment (p a) (p b)
  have hγ:=g.segment_spec (p a) (p b)
  have hm (t : I) : γ t ∈ ball (p a) (r/4) := by
    rw [mem_ball,dist_comm,hγ.dist_from_source t.property,hpab]
    have hh : (t:ℝ)*dist a b≤dist a b := by nlinarith [t.property.2,dist_nonneg (x:=a) (y:=b)]
    exact hh.trans_lt hab
  let f : I → E := fun t => (h.out (p a) ⟨a,rfl⟩ ⟨γ t,hm t⟩).val
  have hf : Continuous f := continuous_subtypeVal.comp ((h.out_isometry (p a) ⟨a,rfl⟩).continuous.comp
    ((continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn).subtype_mk hm))
  have hd (t : I) : dist (f t) a=(t:ℝ)*dist a b := by
    rw [show dist (f t) a=dist (γ t) (p a) from h.out_dist _ _ _,dist_comm,hγ.dist_from_source t.property,hpab]
  have h0 : f 0=a := by apply dist_eq_zero.mp; rw [hd]; simp
  have h1 : f 1=b := by
    apply h.nearby_unique
    · have hh:=dist_triangle (f 1) a b
      rw [hd] at hh
      norm_num at hh
      linarith [h.positive]
    · exact (h.out_proj _ _ _).trans hγ.2.1
  exact ⟨⟨f,hf⟩,h0,h1,fun t => h.out_proj _ _ _⟩

namespace LocalGeodesic
variable [CompactSpace X] {r : ℝ} (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)
variable {o : X}

lemma intrinsicDist_eq_of_close {a b : LocalGeodesic o} (hab : dist a b<r/8000) :
    intrinsicDist hr hc g a b=dist a b := by
  apply le_antisymm _ (ordinary_dist_le_intrinsic hr hc g a b)
  obtain ⟨ρ,h0,h1,hp⟩ := (coverData hr hc g).shortSegmentLift g (by linarith : dist a b<(r/2000)/4)
  let rho2 : C(I,LocalGeodesic (endpoint a)) := (⟨(rebase hr hc g a).symm,(rebase hr hc g a).symm.continuous⟩ : C(_, _)).comp ρ
  have hh := length_variation hr hc g (g.segment_spec (endpoint a) (endpoint b)).isLocalSegment rho2
    (fun t => by change endpoint ((rebase hr hc g a).symm (ρ t))=_; rw [rebase_symm_endpoint]; exact hp t) 0 1
  have hh' : intrinsicDist hr hc g a b≤dist (endpoint a) (endpoint b) := by
    simpa [rho2,h0,h1,intrinsicDist,abs_of_nonneg (length_nonneg _)] using hh
  exact hh'.trans (by simpa using endpoint_lipschitz.dist_le_mul a b)

@[instance_reducible] def intrinsicMetric : MetricSpace (LocalGeodesic o) :=
  MetricSpace.ofDistTopology (intrinsicDist hr hc g) (intrinsicDist_self hr hc g)
    (intrinsicDist_comm hr hc g) (intrinsicDist_triangle hr hc g)
    (by intro s
        rw [Metric.isOpen_iff]
        constructor
        · intro hs a ha
          obtain ⟨ε,hε,he⟩:=hs a ha
          exact ⟨ε,hε,fun b hb => he (by rw [mem_ball,dist_comm]; exact (ordinary_dist_le_intrinsic hr hc g a b).trans_lt hb)⟩
        · intro hs a ha
          obtain ⟨ε,hε,he⟩:=hs a ha
          refine ⟨min ε (r/8000),lt_min hε (by positivity),fun b hb => ?_⟩
          have hb' : dist a b< min ε (r/8000) := by simpa [mem_ball,dist_comm] using hb
          apply he b
          rw [intrinsicDist_eq_of_close hr hc g (lt_min_iff.mp hb').2]
          exact (lt_min_iff.mp hb').1)
    (fun _ _ => intrinsicDist_eq_zero hr hc g)

end LocalGeodesic
end HyperbolicObstruction
end
end

end OAI
