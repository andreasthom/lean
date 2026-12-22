/-
Adapted from OpenAI, A hyperbolic group with no geometric CAT(0) action, Apache-2.0.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Geometry/HyperbolicGroups
Selected and ported to Lean 4.37.0 from DevelopmentGeodesic,
DevelopmentRadial,
UniformGeodesicProper,
DevelopmentProper,
DevelopmentDeck,
DevelopmentGeometricAction,
DevelopmentCATZero,
LocalGeodesic.
-/
module
public import NonSofic.OpenAI.Length

@[expose] public section

/-! ## DevelopmentGeodesic -/
namespace OAI

section

noncomputable section
open Set Metric
open scoped unitInterval Topology
namespace HyperbolicObstruction.LocalGeodesic
variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable {r : ℝ} (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)
variable {o : X}

lemma joining_length_variation (x a b : LocalGeodesic o) (s t : I) :
    |intrinsicDist hr hc g x (joining hr hc g a b s)-intrinsicDist hr hc g x (joining hr hc g a b t)|≤
      |(s:ℝ)-t| *intrinsicDist hr hc g a b := by
  let c := (rebase hr hc g a).symm b
  let rho2 : C(I,LocalGeodesic (endpoint x)) :=
    (⟨(rebase hr hc g x).symm,(rebase hr hc g x).symm.continuous⟩ : C(_,_)).comp (joining hr hc g a b)
  have hh := length_variation hr hc g c.localSegment rho2 (fun t => by simp [rho2,c]) s t
  exact hh

lemma intrinsicDist_joining_le (a b : LocalGeodesic o) (s t : I) :
    intrinsicDist hr hc g (joining hr hc g a b s) (joining hr hc g a b t)≤
      |(s:ℝ)-t| *intrinsicDist hr hc g a b := by
  have hh := joining_length_variation hr hc g (joining hr hc g a b s) a b s t
  simpa only [intrinsicDist_self,zero_sub,abs_neg,abs_of_nonneg (intrinsicDist_nonneg hr hc g _ _)] using hh

lemma intrinsicDist_to_joining (a b : LocalGeodesic o) (t : I) :
    intrinsicDist hr hc g a (joining hr hc g a b t)=(t:ℝ)*intrinsicDist hr hc g a b := by
  simp [intrinsicDist,joining]

lemma intrinsicDist_joining (a b : LocalGeodesic o) (s t : I) :
    intrinsicDist hr hc g (joining hr hc g a b s) (joining hr hc g a b t)=
      |(s:ℝ)-t| *intrinsicDist hr hc g a b := by
  apply le_antisymm (intrinsicDist_joining_le hr hc g a b s t)
  have hh := intrinsicDist_variation hr hc g a (joining hr hc g a b s) (joining hr hc g a b t)
  rw [intrinsicDist_to_joining,intrinsicDist_to_joining,←sub_mul,abs_mul,abs_of_nonneg (intrinsicDist_nonneg hr hc g a b)] at hh
  exact hh

def developedSegment (a b : LocalGeodesic o) (t : ℝ) : LocalGeodesic o :=
  joining hr hc g a b (projIcc 0 1 zero_le_one t)

lemma developedSegment_spec (a b : LocalGeodesic o) :
    @IsSegment (LocalGeodesic o) (intrinsicMetric hr hc g) (developedSegment hr hc g a b) a b := by
  refine ⟨by simp [developedSegment],by simp [developedSegment],?_⟩
  intro s hs t ht
  change intrinsicDist hr hc g (developedSegment hr hc g a b s) (developedSegment hr hc g a b t)=|s-t| *intrinsicDist hr hc g a b
  simp only [developedSegment,projIcc_of_mem zero_le_one hs,projIcc_of_mem zero_le_one ht]
  exact intrinsicDist_joining hr hc g a b ⟨s,hs⟩ ⟨t,ht⟩

lemma developed_isGeodesic : @IsGeodesic (LocalGeodesic o) (intrinsicMetric hr hc g) :=
  fun a b => ⟨developedSegment hr hc g a b,developedSegment_spec hr hc g a b⟩

lemma endpoint_dist_le_intrinsic (a b : LocalGeodesic o) :
    dist (endpoint a) (endpoint b)≤ intrinsicDist hr hc g a b := by
  have h : dist (endpoint a) (endpoint b)≤dist a b := by simpa using endpoint_lipschitz.dist_le_mul a b
  exact h.trans (ordinary_dist_le_intrinsic hr hc g a b)

lemma endpoint_dist_eq_of_short {a b : LocalGeodesic o} (h : intrinsicDist hr hc g a b<r/8000) :
    dist (endpoint a) (endpoint b)=intrinsicDist hr hc g a b := by
  have hab : dist a b<r/8000 := (ordinary_dist_le_intrinsic hr hc g a b).trans_lt h
  rw [intrinsicDist_eq_of_close hr hc g hab,close_isometry hr hc g (by linarith)]

lemma projected_localSegment {α : ℝ → LocalGeodesic o} {a b : LocalGeodesic o}
    (hα : @IsSegment (LocalGeodesic o) (intrinsicMetric hr hc g) α a b) :
    IsLocalSegment (fun t => endpoint (α t)) (intrinsicDist hr hc g a b) := by
  let A := intrinsicDist hr hc g a b
  have hA : 0≤A := intrinsicDist_nonneg hr hc g a b
  have hcont : ContinuousOn α (Icc 0 1) := @IsSegment.continuousOn _ (intrinsicMetric hr hc g) _ _ _ hα
  refine ⟨hA,endpoint_continuous.comp_continuousOn hcont,r/(8000*(1+A)),by positivity,?_⟩
  intro s hs t ht hst
  have hh : |s-t| *A<r/8000 := by
    have hv := (lt_div_iff₀ (by positivity : 0<8000*(1+A))).mp hst
    have hab:=abs_nonneg (s-t)
    nlinarith
  have he : intrinsicDist hr hc g (α s) (α t)=|s-t| *A := hα.2.2 s hs t ht
  rw [endpoint_dist_eq_of_short hr hc g (by rw [he]; exact hh),he]

lemma developedSegment_unique {α : ℝ → LocalGeodesic o} {a b : LocalGeodesic o}
    (hα : @IsSegment (LocalGeodesic o) (intrinsicMetric hr hc g) α a b) :
    EqOn α (developedSegment hr hc g a b) (Icc 0 1) := by
  let c : LocalGeodesic (endpoint a) := ofReal (projected_localSegment hr hc g hα) (by rw [hα.1])
  let p : C(I,LocalGeodesic o) := ⟨fun t => α t,continuousOn_iff_continuous_domRestrict.mp
    (@IsSegment.continuousOn _ (intrinsicMetric hr hc g) _ _ _ hα)⟩
  let q : C(I,LocalGeodesic o) := ⟨fun t => rebase hr hc g a (initial t c),
    (rebase hr hc g a).continuous.comp (prefix_continuous.comp (continuous_id.prodMk continuous_const))⟩
  have he : (p : I → LocalGeodesic o)=q := (isCoveringMap hr hc g).eq_of_comp_eq p.continuous q.continuous
    (by
      funext t
      change endpoint (α t)=endpoint (rebase hr hc g a (initial t c))
      rw [rebase_endpoint,endpoint_prefix]
      rfl) 0 (by
      change α 0=rebase hr hc g a (initial 0 c)
      rw [prefix_zero,rebase_start,hα.1])
  have hend : rebase hr hc g a c=b := by
    have ht := congrFun he 1
    change α 1=rebase hr hc g a (initial 1 c) at ht
    simpa [hα.2.1] using ht.symm
  have hc' : c=(rebase hr hc g a).symm b := (Homeomorph.eq_symm_apply _).mpr hend
  intro t ht
  have hh:=congrFun he ⟨t,ht⟩
  change α t=rebase hr hc g a (initial ⟨t,ht⟩ c) at hh
  simpa [developedSegment,joining,hc',projIcc_of_mem zero_le_one ht] using hh

end HyperbolicObstruction.LocalGeodesic
end
end

end OAI

/-! ## DevelopmentRadial -/
namespace OAI

section

noncomputable section
open Set Metric
open scoped unitInterval Topology
namespace HyperbolicObstruction.LocalGeodesic
variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable {r : ℝ} (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)
variable {o q : X}

lemma intrinsicDist_map_le (F : C(LocalGeodesic o,LocalGeodesic q))
    (hp : ∀ a, endpoint (F a)=endpoint a) (a b : LocalGeodesic o) :
    intrinsicDist hr hc g (F a) (F b)≤ intrinsicDist hr hc g a b := by
  let c := (rebase hr hc g a).symm b
  let rho2 : C(I,LocalGeodesic (endpoint (F a))) :=
    (⟨(rebase hr hc g (F a)).symm,(rebase hr hc g (F a)).symm.continuous⟩ : C(_,_)).comp
      (F.comp (joining hr hc g a b))
  have hh := length_variation hr hc g c.localSegment rho2
    (fun t => by change endpoint ((rebase hr hc g (F a)).symm (F (joining hr hc g a b t)))=extend c.val t
                 rw [rebase_symm_endpoint,hp,joining_endpoint,extend_coe]) 0 1
  simpa [rho2,c,intrinsicDist,abs_of_nonneg (length_nonneg _)] using hh

lemma intrinsicDist_homeomorph (F : LocalGeodesic o ≃ₜ LocalGeodesic q)
    (hp : ∀ a, endpoint (F a)=endpoint a) (a b : LocalGeodesic o) :
    intrinsicDist hr hc g (F a) (F b)=intrinsicDist hr hc g a b := by
  apply le_antisymm (intrinsicDist_map_le hr hc g ⟨F,F.continuous⟩ hp a b)
  have hpinv : ∀ z, endpoint (F.symm z)=endpoint z := fun z => by simpa using (hp (F.symm z)).symm
  simpa using intrinsicDist_map_le hr hc g ⟨F.symm,F.symm.continuous⟩ hpinv (F a) (F b)

lemma intrinsicDist_rebase (a : LocalGeodesic o) (b c : LocalGeodesic (endpoint a)) :
    intrinsicDist hr hc g (rebase hr hc g a b) (rebase hr hc g a c)=intrinsicDist hr hc g b c :=
  intrinsicDist_homeomorph hr hc g (rebase hr hc g a) (rebase_endpoint hr hc g a) b c

include hr hc g in
omit [CompactSpace X] in
lemma initial_close_dist_le (t : I) {a b : LocalGeodesic o} (hab : dist a b<r/10) :
    dist (initial t a) (initial t b)≤(t:ℝ)*dist a b := by
  apply (ContinuousMap.dist_le (mul_nonneg t.property.1 dist_nonneg)).mpr
  intro u
  change dist (initial t a u) (initial t b u)≤_
  rw [prefix_apply,prefix_apply]
  have hh := a.localSegment.close_chord b.localSegment hr hc g
    (fun s hs => by rw [extend_mem _ hs,extend_mem _ hs]; exact (ContinuousMap.dist_apply_le_dist (⟨s,hs⟩:I)).trans_lt hab)
    ((u:ℝ)*t) (u*t).property
  simp only [show (u:ℝ)*(t:ℝ)=((u*t:I):ℝ) from rfl,extend_coe,extend_zero,extend_one,a.start,b.start,dist_self,mul_zero,zero_add] at hh
  apply hh.trans
  have he : dist (a 1) (b 1)≤dist a b := ContinuousMap.dist_apply_le_dist (1:I)
  change (u:ℝ)*(t:ℝ)*dist (a 1) (b 1)≤(t:ℝ)*dist a b
  nlinarith [u.property.2,t.property.1,dist_nonneg (x:=a 1) (y:=b 1),mul_nonneg t.property.1 (sub_nonneg.mpr u.property.2)]

lemma initial_intrinsicDist_le (t : I) (a b : LocalGeodesic o) :
    intrinsicDist hr hc g (initial t a) (initial t b)≤(t:ℝ)*intrinsicDist hr hc g a b := by
  let ρ:=joining hr hc g a b
  obtain ⟨ε,hε,he⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous ρ.continuous) (r/8000) (by positivity)
  have hh := @local_dist_le_global (LocalGeodesic o) (intrinsicMetric hr hc g)
    (fun u => initial t (ρ (projIcc 0 1 zero_le_one u))) ((t:ℝ)*intrinsicDist hr hc g a b) ε hε
    (by intro u hu v hv huv
        simp only [projIcc_of_mem zero_le_one hu,projIcc_of_mem zero_le_one hv]
        have huv' : dist (ρ ⟨u,hu⟩) (ρ ⟨v,hv⟩)<r/8000 := he (by simpa [Subtype.dist_eq,Real.dist_eq] using huv)
        have hi := initial_close_dist_le hr hc g t (by linarith : dist (ρ ⟨u,hu⟩) (ρ ⟨v,hv⟩)<r/10)
        have hti : (t:ℝ)*dist (ρ ⟨u,hu⟩) (ρ ⟨v,hv⟩)≤dist (ρ ⟨u,hu⟩) (ρ ⟨v,hv⟩) := by
          nlinarith [t.property.2,dist_nonneg (x:=ρ ⟨u,hu⟩) (y:=ρ ⟨v,hv⟩)]
        change intrinsicDist hr hc g (initial t (ρ ⟨u,hu⟩)) (initial t (ρ ⟨v,hv⟩))≤_
        rw [intrinsicDist_eq_of_close hr hc g ((hi.trans hti).trans_lt huv')]
        apply hi.trans
        have hd := ordinary_dist_le_intrinsic hr hc g (ρ ⟨u,hu⟩) (ρ ⟨v,hv⟩)
        rw [show intrinsicDist hr hc g (ρ ⟨u,hu⟩) (ρ ⟨v,hv⟩)=|u-v| *intrinsicDist hr hc g a b from intrinsicDist_joining hr hc g a b ⟨u,hu⟩ ⟨v,hv⟩] at hd
        simpa only [mul_left_comm (t:ℝ)] using mul_le_mul_of_nonneg_left hd t.property.1)
    (s:=0) (t:=1) (by norm_num) (by norm_num)
  change intrinsicDist hr hc g (initial t (ρ _)) (initial t (ρ _))≤_ at hh
  simpa [ρ] using hh

lemma joining_radial (a b c : LocalGeodesic o) (t : I) :
    intrinsicDist hr hc g (joining hr hc g a b t) (joining hr hc g a c t)≤(t:ℝ)*intrinsicDist hr hc g b c := by
  dsimp only [joining,ContinuousMap.coe_mk]
  rw [intrinsicDist_rebase]
  have hh := initial_intrinsicDist_le hr hc g t ((rebase hr hc g a).symm b) ((rebase hr hc g a).symm c)
  have he := intrinsicDist_rebase hr hc g a ((rebase hr hc g a).symm b) ((rebase hr hc g a).symm c)
  simpa only [Homeomorph.apply_symm_apply] using hh.trans_eq (congrArg ((t:ℝ)*·) he.symm)

lemma developed_radial : @RadialBusemann (LocalGeodesic o) (intrinsicMetric hr hc g) := by
  intro a b c α β hα hβ t ht
  rw [developedSegment_unique hr hc g hα ht,developedSegment_unique hr hc g hβ ht]
  change intrinsicDist hr hc g (developedSegment hr hc g a b t) (developedSegment hr hc g a c t)≤t*intrinsicDist hr hc g b c
  simp only [developedSegment,projIcc_of_mem zero_le_one ht]
  exact joining_radial hr hc g a b c ⟨t,ht⟩

end HyperbolicObstruction.LocalGeodesic
end
end

end OAI

/-! ## UniformGeodesicProper -/
namespace OAI

section

noncomputable section
open Set Metric
namespace HyperbolicObstruction
variable {X : Type*} [MetricSpace X]

lemma proper_of_uniform_compact_balls (g : IsGeodesic X) {ε : ℝ} (hε : 0<ε)
    (hc : ∀ a : X, IsCompact (closedBall a ε)) : ProperSpace X := by
  have hn (a : X) (n : ℕ) : IsCompact (closedBall a ((n:ℝ)*(ε/2))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨s,hs,hfin,hcover⟩:=ih.finite_cover_balls (by positivity : 0<ε/2)
      have hC : IsCompact (⋃ b ∈ s, closedBall b ε) := hfin.isCompact_biUnion (fun b hb => hc b)
      apply hC.of_isClosed_subset isClosed_closedBall
      intro b hb
      obtain ⟨γ,hγ⟩:=g a b
      let t : ℝ := (n:ℝ)/(n+1)
      have ht : t ∈ Icc (0:ℝ) 1 := by
        constructor
        · dsimp [t]; positivity
        · dsimp [t]; apply (div_le_one (by positivity)).mpr; linarith
      have hd : dist a b≤(n+1:ℝ)*(ε/2) := by simpa [mem_closedBall,dist_comm] using hb
      have hda : dist (γ t) a≤(n:ℝ)*(ε/2) := by
        have distanceFromSource : dist (γ t) a = t * dist a b := by
          simpa [hγ.1, abs_of_nonneg ht.1] using hγ.2.2 t ht 0 (by norm_num)
        rw [distanceFromSource]
        calc
          _ ≤ t*((n+1:ℝ)*(ε/2)) := mul_le_mul_of_nonneg_left hd ht.1
          _ = _ := by dsimp [t]; field_simp
      have hdb : dist b (γ t)≤ε/2 := by
        have hh:=hγ.2.2 1 (by norm_num) t ht
        rw [hγ.2.1,abs_of_nonneg (by linarith [ht.2] : 0≤1-t)] at hh
        rw [hh]
        calc
          _ ≤ (1-t)*((n+1:ℝ)*(ε/2)) := mul_le_mul_of_nonneg_left hd (by linarith [ht.2])
          _ = _ := by dsimp [t]; field_simp; ring
      obtain ⟨c,hcs,hcgt⟩:=mem_iUnion₂.mp (hcover hda)
      apply mem_iUnion₂.mpr
      refine ⟨c,hcs,?_⟩
      have hct : dist (γ t) c<ε/2 := hcgt
      exact (dist_triangle b (γ t) c).trans (by linarith)
  apply ProperSpace.of_isCompact_closedBall_of_le 0
  intro a R hR
  obtain ⟨n,hnR⟩:=exists_nat_gt (R/(ε/2))
  apply (hn a n).of_isClosed_subset isClosed_closedBall
  apply closedBall_subset_closedBall
  exact ((div_lt_iff₀ (by positivity : 0<ε/2)).mp hnR).le
end HyperbolicObstruction
end
end

end OAI

/-! ## DevelopmentProper -/
namespace OAI

section

noncomputable section
open Set Metric
open scoped unitInterval Topology
namespace HyperbolicObstruction
variable {E X : Type*} [MetricSpace E] [MetricSpace X]

lemma UniformMetricCoverData.isCompact_closedBall [ProperSpace X] {p : E → X} {r : ℝ}
    (h : UniformMetricCoverData p r) (a : E) {ε : ℝ} (hε : ε<r/4) :
    IsCompact (closedBall a ε) := by
  let f : closedBall (p a) ε → E := fun y => (h.out (p a) ⟨a,rfl⟩ ⟨y.val,y.property.trans_lt hε⟩).val
  have hf : Continuous f := continuous_subtypeVal.comp ((h.out_isometry (p a) ⟨a,rfl⟩).continuous.comp
    (continuous_subtypeVal.subtype_mk (fun y => y.property.trans_lt hε)))
  have he : range f=closedBall a ε := by
    ext b
    constructor
    · rintro ⟨y,rfl⟩
      change dist (f y) a≤ε
      rw [show dist (f y) a=dist y.val (p a) from h.out_dist _ _ _]
      exact y.property
    · intro hb
      have hba : dist b a≤ε := hb
      have hpba : dist (p b) (p a)=dist b a := h.local_dist _ _ (by linarith [h.positive])
      let y : closedBall (p a) ε := ⟨p b,by change dist (p b) (p a)≤ε; rw [hpba]; exact hba⟩
      refine ⟨y,?_⟩
      apply h.nearby_unique
      · have hh := dist_triangle (f y) a b
        rw [show dist (f y) a=dist y.val (p a) from h.out_dist _ _ _,dist_comm a b] at hh
        change dist (p b) (p a)+dist b a≥dist (f y) b at hh
        rw [hpba] at hh
        linarith [h.positive]
      · exact h.out_proj _ _ _
  rw [←he]
  exact isCompact_range hf

namespace LocalGeodesic
variable [CompactSpace X] {r : ℝ} (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)
variable {o : X}

lemma developed_smallBall_compact (a : LocalGeodesic o) :
    @IsCompact (LocalGeodesic o) (intrinsicMetric hr hc g).toUniformSpace.toTopologicalSpace
      (@closedBall (LocalGeodesic o) (intrinsicMetric hr hc g).toPseudoMetricSpace a (r/32000)) := by
  have he : @closedBall (LocalGeodesic o) (intrinsicMetric hr hc g).toPseudoMetricSpace a (r/32000)=
      closedBall a (r/32000) := by
    ext b
    change intrinsicDist hr hc g b a≤r/32000 ↔ dist b a≤r/32000
    constructor
    · intro h; exact (ordinary_dist_le_intrinsic hr hc g b a).trans h
    · intro h
      rw [intrinsicDist_eq_of_close hr hc g (by linarith : dist b a<r/8000)]
      exact h
  rw [he]
  exact (coverData hr hc g).isCompact_closedBall a (by linarith : r/32000<(r/2000)/4)

lemma developed_proper : @ProperSpace (LocalGeodesic o) (intrinsicMetric hr hc g).toPseudoMetricSpace :=
  @proper_of_uniform_compact_balls (LocalGeodesic o) (intrinsicMetric hr hc g)
    (developed_isGeodesic hr hc g) (r/32000) (by positivity) (developed_smallBall_compact hr hc g)
end LocalGeodesic
end HyperbolicObstruction
end
end

end OAI

/-! ## DevelopmentDeck -/
namespace OAI

section

noncomputable section
open Set Metric
open scoped unitInterval Topology
namespace HyperbolicObstruction.LocalGeodesic
variable {X : Type*} [MetricSpace X]

def deckSubgroup (o : X) : Subgroup (LocalGeodesic o ≃ₜ LocalGeodesic o) where
  carrier := {f | ∀ a, endpoint (f a)=endpoint a}
  one_mem' := fun _ => rfl
  mul_mem' hf hg a := (hf _).trans (hg a)
  inv_mem' := by
    intro f hf a
    change endpoint (f.symm a)=endpoint a
    have hh:=hf (f.symm a)
    rw [Homeomorph.apply_symm_apply] at hh
    exact hh.symm

abbrev Deck (o : X) := deckSubgroup o

instance (o : X) : MulAction (Deck o) (LocalGeodesic o) where
  smul d a := d.val a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] lemma deck_endpoint {o : X} (d : Deck o) (a : LocalGeodesic o) : endpoint (d • a)=endpoint a := d.property a
instance {o : X} : ContinuousConstSMul (Deck o) (LocalGeodesic o) where
  continuous_const_smul d := d.val.continuous

variable [CompactSpace X] {r : ℝ} (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)
variable {o : X}
include hr hc g
lemma deck_ext {d e : Deck o} (a : LocalGeodesic o) (h : d • a=e • a) : d=e := by
  apply Subtype.ext
  apply Homeomorph.ext
  exact congrFun ((isCoveringMap hr hc g).eq_of_comp_eq d.val.continuous e.val.continuous
    (by funext z; exact (d.property z).trans (e.property z).symm) a h)

lemma deck_exists (a b : LocalGeodesic o) (h : endpoint b=endpoint a) : ∃ d : Deck o, d • a=b := by
  exact ⟨⟨basedHomeomorph hr hc g a b h,fun z => basedLift_endpoint hr hc g a b h z⟩,
    basedLift_start hr hc g a b h⟩

omit [CompactSpace X] hr hc in
lemma endpoint_surjective : Function.Surjective (@endpoint X _ o) := by
  intro y
  exact ⟨ofReal (g.segment_spec o y).isLocalSegment (g.segment_spec o y).1,(g.segment_spec o y).2.1⟩

lemma deck_quotientCovering : IsQuotientCoveringMap (@endpoint X _ o) (Deck o) where
  toIsQuotientMap := (isCoveringMap hr hc g).isQuotientMap (endpoint_surjective g)
  continuous_const_smul d := continuous_const_smul d
  apply_eq_iff_mem_orbit := by
    intro a b
    constructor
    · intro hh
      obtain ⟨d,hd⟩:=deck_exists hr hc g b a hh
      exact ⟨d,hd⟩
    · rintro ⟨d,rfl⟩
      exact deck_endpoint d b
  disjoint a := by
    refine ⟨ball a (r/16000),ball_mem_nhds a (by positivity),?_⟩
    intro d hd
    obtain ⟨z,⟨b,hb,rfl⟩,hdb⟩:=hd
    apply deck_ext hr hc g b
    change d • b=b
    apply (coverData hr hc g).nearby_unique
    · have hh:=dist_triangle (d • b) a b
      have hb' : dist b a<r/16000 := hb
      have hd' : dist (d • b) a<r/16000 := hdb
      rw [dist_comm a b] at hh
      linarith
    · exact deck_endpoint d b

omit hr hc g in
def deckIsometry (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X) (d : Deck o) :
    letI := intrinsicMetric (o:=o) hr hc g
    LocalGeodesic o ≃ᵢ LocalGeodesic o := by
  letI := intrinsicMetric (o:=o) hr hc g
  exact {
    toEquiv := d.val.toEquiv
    isometry_toFun := Isometry.of_dist_eq (intrinsicDist_homeomorph hr hc g d.val d.property)}

omit hr hc g in
def deckIsometricAction (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X) :
    letI := intrinsicMetric (o:=o) hr hc g
    Deck o →* (LocalGeodesic o ≃ᵢ LocalGeodesic o) := by
  letI := intrinsicMetric (o:=o) hr hc g
  exact {
    toFun := deckIsometry hr hc g
    map_one' := IsometryEquiv.ext (fun _ => rfl)
    map_mul' := fun _ _ => IsometryEquiv.ext (fun _ => rfl)}

omit hr hc g in
def deckPiOneEquiv (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X) :
    FundamentalGroup X o ≃* Deck o :=
  ((deck_quotientCovering hr hc g).fundamentalGroupEquiv ⟨constant o,rfl⟩).trans (MulEquiv.inv' (Deck o)).symm

end HyperbolicObstruction.LocalGeodesic
end
end

end OAI

/-! ## DevelopmentGeometricAction -/
namespace OAI

section

noncomputable section
open Set Metric
open scoped unitInterval Topology
namespace HyperbolicObstruction.LocalGeodesic
variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable {r : ℝ} (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)
variable {o : X}

lemma rebase_constant_apply (a : LocalGeodesic o) : rebase hr hc g (constant o) a=a := by
  apply congrFun ((isCoveringMap hr hc g).eq_of_comp_eq (rebase hr hc g (constant o)).continuous continuous_id
    (by funext z; exact rebase_endpoint hr hc g (constant o) z) (constant o) (rebase_start hr hc g (constant o)))

lemma intrinsicDist_constant (a : LocalGeodesic o) : intrinsicDist hr hc g (constant o) a=a.length := by
  have hh : (rebase hr hc g (constant o)).symm a=a := by
    apply (Homeomorph.symm_apply_eq _).mpr
    exact (rebase_constant_apply hr hc g a).symm
  unfold intrinsicDist
  exact congrArg (@length X _ o) hh

def deckGeometricAction : @GeometricAction (Deck o) (LocalGeodesic o) _ (intrinsicMetric hr hc g) := by
  have hdisc := (coverData (o:=o) hr hc g).discrete_fiber o
  letI := intrinsicMetric (o:=o) hr hc g
  letI := developed_proper (o:=o) hr hc g
  refine ⟨deckIsometricAction hr hc g,?_,?_⟩
  · intro C hC
    let a : LocalGeodesic o := constant o
    obtain ⟨R,hR⟩:=hC.isBounded.subset_closedBall a
    let F : Set (LocalGeodesic o) := endpoint ⁻¹' {o}
    have hFclosed : IsClosed F := isClosed_singleton.preimage endpoint_continuous
    have hFdisc : IsDiscrete F := isDiscrete_iff_discreteTopology.mpr hdisc
    have hfin : (closedBall a (2*R) ∩ F).Finite :=
      ((isCompact_closedBall a (2*R)).inter_right hFclosed).finite (hFdisc.mono inter_subset_right)
    have hmap : Function.Injective (fun d : Deck o => d • a) := fun d e h => deck_ext hr hc g a h
    apply ((hfin.preimage hmap.injOn)).subset
    intro d hd
    obtain ⟨x,hx,hdx⟩:=hd
    refine ⟨?_,?_⟩
    · have hx' : dist x a≤R := hR hx
      have hdx' : dist (d • x) a≤R := hR hdx
      have he : dist (d • a) (d • x)=dist a x := (deckIsometry hr hc g d).isometry.dist_eq a x
      have ht:=dist_triangle (d • a) (d • x) a
      rw [he,dist_comm a x] at ht
      exact ht.trans (by linarith)
    · change endpoint (d • a)=o
      rw [deck_endpoint]
      rfl
  · obtain ⟨R,hR⟩:=(isCompact_univ : IsCompact (univ : Set X)).isBounded.subset_closedBall o
    refine ⟨closedBall (constant o) R,isCompact_closedBall _ _,?_⟩
    intro b
    let c : LocalGeodesic o := ofReal (g.segment_spec o (endpoint b)).isLocalSegment (g.segment_spec o (endpoint b)).1
    have hcend : endpoint c=endpoint b := (g.segment_spec o (endpoint b)).2.1
    have hcC : c ∈ closedBall (constant o) R := by
      change intrinsicDist hr hc g c (constant o)≤R
      rw [intrinsicDist_comm,intrinsicDist_constant]
      change (ofReal (g.segment_spec o (endpoint b)).isLocalSegment (g.segment_spec o (endpoint b)).1).length≤R
      rw [ofReal_length]
      have hh : dist (endpoint b) o≤R := hR (mem_univ _)
      simpa [dist_comm] using hh
    obtain ⟨d,hd⟩:=deck_exists hr hc g c b hcend.symm
    exact ⟨d,c,hcC,hd⟩

end HyperbolicObstruction.LocalGeodesic
end
end

end OAI

/-! ## DevelopmentCATZero -/
namespace OAI

section

noncomputable section
open Set Metric
open scoped unitInterval Topology
namespace HyperbolicObstruction
variable {X : Type*} [MetricSpace X]

theorem catZero_of_localCN_radial (g : IsGeodesic X) (hb : RadialBusemann X)
    (hl : ∀ m : X, ∃ r : ℝ, 0<r ∧ ∀ a b z : X,
      a ∈ Metric.ball m r → b ∈ Metric.ball m r → z ∈ Metric.ball m r →
      dist a m=dist a b/2 → dist m b=dist a b/2 →
      dist z m^2≤(dist z a^2+dist z b^2)/2-dist a b^2/4) : CATZero X := by
  apply catZero_of_segment_midpoint g
  intro γ x y hγ z
  let m := γ (1/2)
  obtain ⟨r,hr,hcat⟩ := hl m
  let α : ℝ → X := fun u => γ ((1-u)*(1/2)+u*0)
  let β : ℝ → X := fun u => γ ((1-u)*(1/2)+u*1)
  have hα : IsSegment α m x := by simpa [α,m,hγ.1] using hγ.reparam (by norm_num : (1/2:ℝ) ∈ Icc 0 1) (by norm_num : (0:ℝ) ∈ Icc 0 1)
  have hβ : IsSegment β m y := by simpa [β,m,hγ.2.1] using hγ.reparam (by norm_num : (1/2:ℝ) ∈ Icc 0 1) (by norm_num : (1:ℝ) ∈ Icc 0 1)
  obtain ⟨δ,hδ⟩ := g m z
  have hmx : dist m x=dist x y/2 := by
    have hh := hγ.2.2 (1/2) (by norm_num) 0 (by norm_num)
    simpa [m,hγ.1,div_eq_mul_inv,mul_comm] using hh
  have hmy : dist m y=dist x y/2 := by
    have hh := hγ.2.2 (1/2) (by norm_num) 1 (by norm_num)
    norm_num at hh
    simpa [m,hγ.2.1,div_eq_mul_inv,mul_comm] using hh
  let R : ℝ := 1+dist x y+dist m z
  have hR : 0<R := by dsimp [R]; linarith [dist_nonneg (x:=x) (y:=y),dist_nonneg (x:=m) (y:=z)]
  let t : ℝ := min (1/2) (r/(2*R))
  have ht0 : 0<t := lt_min (by norm_num) (div_pos hr (by positivity))
  have ht1 : t≤1 := (min_le_left _ _).trans (by norm_num)
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨ht0.le,ht1⟩
  have htR : t*R≤r/2 := by
    have hh := (le_div_iff₀ (by positivity : 0<2*R)).mp (min_le_right (1/2:ℝ) (r/(2*R)))
    change t*(2*R)≤r at hh
    linarith
  have hdx : dist m (α t)=t*dist x y/2 := by rw [hα.dist_from_source ht,hmx]; ring
  have hdy : dist m (β t)=t*dist x y/2 := by rw [hβ.dist_from_source ht,hmy]; ring
  have hdz : dist m (δ t)=t*dist m z := hδ.dist_from_source ht
  have hxy : dist (α t) (β t)=t*dist x y := by
    have htlo : (1-t)*(1/2)+t*0 ∈ Icc (0:ℝ) 1 := ⟨by nlinarith [ht.2],by nlinarith [ht.1]⟩
    have hthi : (1-t)*(1/2)+t*1 ∈ Icc (0:ℝ) 1 := ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩
    dsimp [α,β]
    rw [hγ.2.2 _ htlo _ hthi,show (1-t)*(1/2)+t*0-((1-t)*(1/2)+t*1) = -t by ring,
      abs_neg,abs_of_nonneg ht0.le]
  have ha : α t ∈ Metric.ball m r := by
    rw [Metric.mem_ball,dist_comm,hdx]
    have hh : dist x y≤R := by dsimp [R]; linarith [dist_nonneg (x:=m) (y:=z)]
    nlinarith [mul_le_mul_of_nonneg_left hh ht0.le,dist_nonneg (x:=x) (y:=y)]
  have hc : β t ∈ Metric.ball m r := by
    rw [Metric.mem_ball,dist_comm,hdy]
    have hh : dist x y≤R := by dsimp [R]; linarith [dist_nonneg (x:=m) (y:=z)]
    nlinarith [mul_le_mul_of_nonneg_left hh ht0.le,dist_nonneg (x:=x) (y:=y)]
  have hz : δ t ∈ Metric.ball m r := by
    rw [Metric.mem_ball,dist_comm,hdz]
    have hh : dist m z≤R := by dsimp [R]; linarith [dist_nonneg (x:=x) (y:=y)]
    linarith [mul_le_mul_of_nonneg_left hh ht0.le]
  have hcn := hcat (α t) (β t) (δ t) ha hc hz
    (by rw [dist_comm,hdx,hxy]) (by rw [hdy,hxy])
  rw [dist_comm (δ t) m,hdz,hxy] at hcn
  have hxa := hb m z x δ α hδ hα t ht
  have hya := hb m z y δ β hδ hβ t ht
  have hx2 := (sq_le_sq₀ (dist_nonneg (x:=δ t) (y:=α t)) (by positivity)).mpr hxa
  have hy2 := (sq_le_sq₀ (dist_nonneg (x:=δ t) (y:=β t)) (by positivity)).mpr hya
  have hres : t^2*(dist m z^2-((dist z x^2+dist z y^2)/2-dist x y^2/4))≤0 := by
    nlinarith
  have hh : dist m z^2-((dist z x^2+dist z y^2)/2-dist x y^2/4)≤0 := by
    by_contra! hpos
    exact (not_lt_of_ge hres) (mul_pos (sq_pos_of_pos ht0) hpos)
  dsimp [m] at hh
  rw [dist_comm (γ (1/2)) z] at hh
  linarith

end HyperbolicObstruction
end
end

end OAI

/-! ## LocalGeodesic -/
namespace OAI

section
noncomputable section
open Set Metric
open scoped unitInterval Topology
namespace HyperbolicObstruction
variable {X : Type*} [MetricSpace X]

namespace LocalGeodesic
variable [CompactSpace X] {r : ℝ} (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)
variable {o : X}
lemma developed_catZero : @CATZero (LocalGeodesic o) (intrinsicMetric hr hc g) := by
  apply @catZero_of_localCN_radial (LocalGeodesic o) (intrinsicMetric hr hc g) (developed_isGeodesic hr hc g) (developed_radial hr hc g)
  intro m
  refine ⟨r/32000,by positivity,?_⟩
  intro a b z ha hb hz ham hmb
  change intrinsicDist hr hc g a m<r/32000 at ha
  change intrinsicDist hr hc g b m<r/32000 at hb
  change intrinsicDist hr hc g z m<r/32000 at hz
  have hmz := intrinsicDist_comm hr hc g z m
  have hma := intrinsicDist_comm hr hc g a m
  have hmb' := intrinsicDist_comm hr hc g b m
  have dab : intrinsicDist hr hc g a b<r/8000 := by linarith [intrinsicDist_triangle hr hc g a m b]
  have dza : intrinsicDist hr hc g z a<r/8000 := by linarith [intrinsicDist_triangle hr hc g z m a]
  have dzb : intrinsicDist hr hc g z b<r/8000 := by linarith [intrinsicDist_triangle hr hc g z m b]
  have eam := endpoint_dist_eq_of_short hr hc g (by linarith : intrinsicDist hr hc g a m<r/8000)
  have ebm := endpoint_dist_eq_of_short hr hc g (by linarith : intrinsicDist hr hc g b m<r/8000)
  have ezm := endpoint_dist_eq_of_short hr hc g (by linarith : intrinsicDist hr hc g z m<r/8000)
  have eab := endpoint_dist_eq_of_short hr hc g dab
  have eza := endpoint_dist_eq_of_short hr hc g dza
  have ezb := endpoint_dist_eq_of_short hr hc g dzb
  obtain ⟨U,hU,hCAT⟩ := hc (endpoint m)
  have haU : endpoint a ∈ U := hU (by rw [mem_ball,eam]; linarith)
  have hbU : endpoint b ∈ U := hU (by rw [mem_ball,ebm]; linarith)
  have hzU : endpoint z ∈ U := hU (by rw [mem_ball,ezm]; linarith)
  have hmU : endpoint m ∈ U := hU (mem_ball_self hr)
  have hcn := CATZero.cn_of_dist hCAT (x:=⟨endpoint a,haU⟩) (y:=⟨endpoint b,hbU⟩)
    (p:=⟨endpoint m,hmU⟩) ⟨endpoint z,hzU⟩ (t:=1/2) (by norm_num)
    (by change dist (endpoint a) (endpoint m)=(1/2)*dist (endpoint a) (endpoint b)
        rw [eam,eab]; change intrinsicDist hr hc g a m=intrinsicDist hr hc g a b/2 at ham; linarith)
    (by change dist (endpoint m) (endpoint b)=(1-1/2)*dist (endpoint a) (endpoint b)
        rw [dist_comm,ebm,eab]
        change intrinsicDist hr hc g m b=intrinsicDist hr hc g a b/2 at hmb
        linarith)
  change dist (endpoint z) (endpoint m)^2≤(1-1/2)*dist (endpoint z) (endpoint a)^2+
    (1/2)*dist (endpoint z) (endpoint b)^2-(1/2)*(1-1/2)*dist (endpoint a) (endpoint b)^2 at hcn
  rw [ezm,eza,ezb,eab] at hcn
  change intrinsicDist hr hc g z m^2≤(intrinsicDist hr hc g z a^2+intrinsicDist hr hc g z b^2)/2-intrinsicDist hr hc g a b^2/4
  linarith
end LocalGeodesic
end HyperbolicObstruction
end
end

end OAI
