/-
Adapted from OpenAI, A hyperbolic group with no geometric CAT(0) action, Apache-2.0.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Geometry/HyperbolicGroups
Selected and ported to Lean 4.37.0 from StationaryInterpolation,
LocalSegmentTools,
LocalSegmentContinuation,
UniformMetricCover,
LocalGeodesicCover,
LocalGeodesicContraction.
-/
module
public import NonSofic.OpenAI.Segments

@[expose] public section

/-! ## StationaryInterpolation -/
namespace OAI

section

/-! A midpoint-stationary short polygon interpolates to an actual
constant-speed local geodesic, rather than merely to a combinatorial chain. -/
noncomputable section
open Set Metric
namespace HyperbolicObstruction
variable {X : Type*} [MetricSpace X]

abbrev IsGeodesic.segment (g : IsGeodesic X) (a b : X) : ℝ → X := (g a b).choose
lemma IsGeodesic.segment_spec (g : IsGeodesic X) (a b : X) : IsSegment (g.segment a b) a b :=
  (g a b).choose_spec

lemma UniformLocalCATZero.segment_unique {r : ℝ} (hc : UniformLocalCATZero (X:=X) r)
    {a b : X} {α β : ℝ → X} (hα : IsSegment α a b) (hβ : IsSegment β a b)
    (hab : dist a b < r) : EqOn α β (Icc 0 1) := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hab
  obtain ⟨U,hU,hcat⟩ := hc a
  have ha : a ∈ U := hU (mem_ball_self hr)
  have hb : b ∈ U := hU (by simpa [mem_ball,dist_comm] using hab)
  intro t ht
  have hmem {γ : ℝ → X} (hγ : IsSegment γ a b) : γ t ∈ U := by
    apply hU
    rw [mem_ball,dist_comm,hγ.dist_from_source ht]
    have hh : t*dist a b  ≤  dist a b := by nlinarith [ht.2,dist_nonneg (x:=a) (y:=b)]
    exact hh.trans_lt hab
  have he {γ : ℝ → X} (hγ : IsSegment γ a b) :
      (⟨γ t,hmem hγ⟩ : U)=CATZero.segment hcat ⟨a,ha⟩ ⟨b,hb⟩ t := by
    apply CATZero.eq_segment_of_dist hcat ht
    · exact hγ.dist_from_source ht
    · change dist (γ t) b=(1-t)*dist a b
      have hh := hγ.2.2 t ht 1 (by norm_num)
      rw [hγ.2.1,abs_of_nonpos (sub_nonpos.mpr ht.2)] at hh
      simpa only [neg_sub] using hh
  exact congrArg Subtype.val ((he hα).trans (he hβ).symm)

namespace StationaryInterpolation
variable (g : IsGeodesic X) {r : ℝ} (hc : UniformLocalCATZero (X:=X) r)
  {N : ℕ} (hN : 0 < N) (p : ℕ → X)
  (hshort : ∀ i, i < N → dist (p i) (p (i+1)) < r)
  (hmid : ∀ i, i+2 ≤ N → p (i+1)=g.midpoint (p i) (p (i+2)))

abbrev edge : ℕ → ℝ → X := fun i => g.segment (p i) (p (i+1))
lemma edge_spec (i : ℕ) : IsSegment (edge g p i) (p i) (p (i+1)) := g.segment_spec _ _

include hmid in
lemma edge_length_eq {i : ℕ} (hi : i < N) :
    dist (p i) (p (i+1))=dist (p 0) (p 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he := hmid i (by omega)
    have hl := g.dist_left_midpoint (p i) (p (i+2))
    have hr := g.dist_midpoint_right (p i) (p (i+2))
    rw [←he] at hl hr
    change dist (p (i+1)) (p (i+2))=_
    rw [hr,←hl,ih (by omega)]

include hc hshort hmid in
lemma double_eq {i : ℕ} (hi : i+2 ≤ N) {t : ℝ} (ht : t ∈ Icc (i:ℝ) ((i:ℝ)+2)) :
    SegmentChain.curve hN p (edge g p) t = g.segment (p i) (p (i+2)) ((t-i)/2) := by
  let δ := g.segment (p i) (p (i+2))
  have hd : IsSegment δ (p i) (p (i+2)) := g.segment_spec _ _
  have hm : δ (1/2)=p (i+1) := (hmid i hi).symm
  have hzero : δ 0=p i := hd.1
  have hone : δ 1=p (i+2) := hd.2.1
  have hleft : IsSegment (fun u => δ (u/2)) (p i) (p (i+1)) := by
    have hh := hd.reparam (by norm_num : (0:ℝ) ∈ Icc 0 1) (by norm_num : (1/2:ℝ) ∈ Icc 0 1)
    simpa only [mul_zero,zero_add,mul_one_div,hzero,hm] using hh
  have hright : IsSegment (fun u => δ ((1+u)/2)) (p (i+1)) (p (i+2)) := by
    have hh := hd.reparam (by norm_num : (1/2:ℝ) ∈ Icc 0 1) (by norm_num : (1:ℝ) ∈ Icc 0 1)
    rw [hm,hone] at hh
    convert hh using 1
    funext u
    congr 1
    ring
  by_cases hle : t ≤ (i:ℝ)+1
  · let j : Fin N := ⟨i,by omega⟩
    have htj : t ∈ Icc (j:ℝ) ((j:ℝ)+1) := ⟨ht.1,hle⟩
    rw [SegmentChain.curve_eq hN p (edge g p) (fun k _ => edge_spec g p k) j htj]
    exact hc.segment_unique (edge_spec g p i) hleft (hshort i (by omega))
      ⟨by linarith [ht.1],by linarith⟩
  · let j : Fin N := ⟨i+1,by omega⟩
    have htj : t ∈ Icc (j:ℝ) ((j:ℝ)+1) := by
      change (i+1:ℕ) ≤ t ∧ t ≤ (i+1:ℕ)+1
      push_cast
      constructor <;> linarith [ht.2]
    rw [SegmentChain.curve_eq hN p (edge g p) (fun k _ => edge_spec g p k) j htj]
    have hh := hc.segment_unique (edge_spec g p (i+1)) hright (hshort (i+1) (by omega))
      (show t-(i+1:ℕ) ∈ Icc (0:ℝ) 1 from by push_cast; constructor <;> linarith [ht.2])
    change g.segment (p (i+1)) (p (i+1+1)) (t-(i+1:ℕ))=_ at hh
    convert hh using 1
    dsimp [δ]
    congr 1
    push_cast
    ring

include hc hshort hmid in
lemma curve_local_dist {s t : ℝ} (hs : s ∈ Icc (0:ℝ) N) (ht : t ∈ Icc (0:ℝ) N)
    (hst : |s-t| < 1) :
    dist (SegmentChain.curve hN p (edge g p) s) (SegmentChain.curve hN p (edge g p) t)=
      |s-t| * dist (p 0) (p 1) := by
  obtain ⟨i,hi⟩ := SegmentChain.interval_cover hN hs
  obtain ⟨j,hj⟩ := SegmentChain.interval_cover hN ht
  have same (k : Fin N) (hs' : s ∈ Icc (k:ℝ) ((k:ℝ)+1)) (ht' : t ∈ Icc (k:ℝ) ((k:ℝ)+1)) :
      dist (SegmentChain.curve hN p (edge g p) s) (SegmentChain.curve hN p (edge g p) t)=
        |s-t| * dist (p 0) (p 1) := by
    rw [SegmentChain.curve_eq hN p (edge g p) (fun k _ => edge_spec g p k) k hs',
      SegmentChain.curve_eq hN p (edge g p) (fun k _ => edge_spec g p k) k ht']
    rw [(edge_spec g p k).2.2 _ ⟨by linarith [hs'.1],by linarith [hs'.2]⟩
      _ ⟨by linarith [ht'.1],by linarith [ht'.2]⟩]
    rw [show s-(k:ℝ)-(t-(k:ℝ))=s-t by ring,edge_length_eq g p hmid k.isLt]
  have both (k : ℕ) (hk : k+2 ≤ N) (hs' : s ∈ Icc (k:ℝ) ((k:ℝ)+2))
      (ht' : t ∈ Icc (k:ℝ) ((k:ℝ)+2)) :
      dist (SegmentChain.curve hN p (edge g p) s) (SegmentChain.curve hN p (edge g p) t)=
        |s-t| * dist (p 0) (p 1) := by
    rw [double_eq g hc hN p hshort hmid hk hs',double_eq g hc hN p hshort hmid hk ht']
    rw [(g.segment_spec (p k) (p (k+2))).2.2 _ ⟨by linarith [hs'.1],by linarith [hs'.2]⟩
      _ ⟨by linarith [ht'.1],by linarith [ht'.2]⟩]
    have hd : dist (p k) (p (k+2))=2*dist (p 0) (p 1) := by
      have hh := g.dist_left_midpoint (p k) (p (k+2))
      rw [←hmid k hk,edge_length_eq g p hmid (by omega : k < N)] at hh
      linarith
    rw [hd,show (s-(k:ℝ))/2-(t-(k:ℝ))/2=(s-t)/2 by ring,abs_div]
    norm_num
    ring
  rcases lt_trichotomy i.val j.val with hlt|he|hgt
  · have hji : j.val=i.val+1 := by
      have hjr : (j:ℝ) < (i:ℝ)+2 := by have := (abs_lt.mp hst).1; linarith [hi.2,hj.1]
      have hjn : j.val < i.val+2 := by exact_mod_cast hjr
      omega
    apply both i (by have := j.isLt; omega) ⟨hi.1,by linarith [hi.2]⟩
    have hj1 := hj.1; have hj2 := hj.2
    change (j.val:ℝ) ≤ t at hj1
    change t ≤ (j.val:ℝ)+1 at hj2
    rw [hji] at hj1 hj2
    push_cast at hj1 hj2
    constructor <;> linarith
  · have hij : i=j := Fin.ext he
    subst j
    exact same i hi hj
  · have hij : i.val=j.val+1 := by
      have hir : (i:ℝ) < (j:ℝ)+2 := by have := (abs_lt.mp hst).2; linarith [hi.1,hj.2]
      have hin : i.val < j.val+2 := by exact_mod_cast hir
      omega
    apply both j (by have := i.isLt; omega) _ ⟨hj.1,by linarith [hj.2]⟩
    have hi1 := hi.1; have hi2 := hi.2
    change (i.val:ℝ) ≤ s at hi1
    change s ≤ (i.val:ℝ)+1 at hi2
    rw [hij] at hi1 hi2
    push_cast at hi1 hi2
    constructor <;> linarith

include hc hshort hmid in
lemma isLocalSegment :
    IsLocalSegment (SegmentChain.unitCurve hN p (edge g p)) ((N:ℝ)*dist (p 0) (p 1)) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) dist_nonneg,
    SegmentChain.unitCurve_continuousOn hN p (edge g p) (fun k _ => edge_spec g p k),
    1/(N:ℝ),by positivity,?_⟩
  intro s hs t ht hst
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hin (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : (N:ℝ)*u ∈ Icc (0:ℝ) N :=
    ⟨mul_nonneg hn.le hu.1,by nlinarith [hu.2]⟩
  have hh : |(N:ℝ)*s-(N:ℝ)*t| < 1 := by
    rw [←mul_sub,abs_mul,abs_of_pos hn]
    have hh := (lt_div_iff₀ hn).mp hst
    nlinarith
  unfold SegmentChain.unitCurve
  rw [curve_local_dist g hc hN p hshort hmid (hin s hs) (hin t ht) hh,
    ←mul_sub,abs_mul,abs_of_pos hn]
  ring

end StationaryInterpolation
end HyperbolicObstruction
end
end

end OAI

/-! ## LocalSegmentTools -/
namespace OAI

section

noncomputable section
open Set Metric
namespace HyperbolicObstruction
variable {X : Type*} [MetricSpace X]

lemma IsLocalSegment.dist_le {γ : ℝ → X} {L : ℝ} (h : IsLocalSegment γ L)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (γ s) (γ t) ≤ |s-t| *L := by
  obtain ⟨ε,hε,hlocal⟩ := h.local_dist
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
      le_of_eq (by rw [hlocal _ (hq i (by omega)) _ (hq (i+1) (by omega)) (by rw [hd]; exact hb),hd]))
  have hq0 : q 0=s := by simp [q]
  have hqN : q N=t := by simp [q,ne_of_gt hn']
  rw [hq0,hqN,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  have heq : (N:ℝ)*(|s-t|/(N:ℝ)*L)=|s-t| *L := by field_simp
  simpa only [heq] using hh

lemma IsLocalSegment.reparam {γ : ℝ → X} {L : ℝ} (h : IsLocalSegment γ L)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    IsLocalSegment (fun u => γ ((1-u)*s+u*t)) (|s-t| *L) := by
  have hm (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : (1-u)*s+u*t ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) hs.1) (mul_nonneg hu.1 ht.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hs.2),mul_nonneg hu.1 (sub_nonneg.mpr ht.2)]
  obtain ⟨ε,hε,hd⟩ := h.local_dist
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg,h.continuousOn.comp (by fun_prop) hm,ε,hε,?_⟩
  intro u hu v hv huv
  have he : (1-u)*s+u*t-((1-v)*s+v*t)=(u-v)*(t-s) := by ring
  have hab : |s-t|≤1 := abs_le.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩
  rw [hd _ (hm u hu) _ (hm v hv) (by rw [he,abs_mul,abs_sub_comm t s]; nlinarith [mul_le_mul_of_nonneg_left hab (abs_nonneg (u-v))]),he,abs_mul,abs_sub_comm t s]
  ring

lemma IsLocalSegment.length_unique {γ : ℝ → X} {L M : ℝ}
    (hL : IsLocalSegment γ L) (hM : IsLocalSegment γ M) : L=M := by
  obtain ⟨ε,hε,hd⟩ := hL.local_dist
  obtain ⟨δ,hδ,hd'⟩ := hM.local_dist
  let t := min (1/2:ℝ) (min (ε/2) (δ/2))
  have ht : 0<t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ht1 : t≤1 := (min_le_left _ _).trans (by norm_num)
  have hte : t<ε := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have htd : t<δ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  have h0t : |(0:ℝ)-t|=t := by rw [zero_sub,abs_neg,abs_of_pos ht]
  have h1 := hd 0 (by norm_num) t ⟨ht.le,ht1⟩ (by rw [h0t]; exact hte)
  have h2 := hd' 0 (by norm_num) t ⟨ht.le,ht1⟩ (by rw [h0t]; exact htd)
  rw [h0t] at h1 h2
  nlinarith

lemma IsLocalSegment.close_length {α β : ℝ → X} {A B r : ℝ}
    (hα : IsLocalSegment α A) (hβ : IsLocalSegment β B)
    (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)
    (hclose : ∀ t ∈ Icc (0:ℝ) 1, dist (α t) (β t)<r/10)
    (h0 : α 0=β 0) : |A-B|≤dist (α 1) (β 1) := by
  obtain ⟨ε,hε,hd⟩ := hα.local_dist
  obtain ⟨δ,hδ,hd'⟩ := hβ.local_dist
  let t := min (1/2:ℝ) (min (ε/2) (δ/2))
  have ht : 0<t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ht1 : t≤1 := (min_le_left _ _).trans (by norm_num)
  have hte : t<ε := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have htd : t<δ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  have h0t : |(0:ℝ)-t|=t := by rw [zero_sub,abs_neg,abs_of_pos ht]
  have h1 := hd 0 (by norm_num) t ⟨ht.le,ht1⟩ (by rw [h0t]; exact hte)
  have h2 := hd' 0 (by norm_num) t ⟨ht.le,ht1⟩ (by rw [h0t]; exact htd)
  rw [h0t] at h1 h2
  have hh := abs_dist_sub_le (α t) (β t) (α 0)
  rw [dist_comm (α t) (α 0),dist_comm (β t) (α 0),h1,h0,h2] at hh
  have hc' := hα.close_chord hβ hr hc g hclose t ⟨ht.le,ht1⟩
  rw [h0,dist_self,mul_zero,zero_add] at hc'
  rw [←mul_sub,abs_mul,abs_of_pos ht] at hh
  exact (le_of_mul_le_mul_left (hh.trans hc') ht)

end HyperbolicObstruction
end
end

end OAI

/-! ## LocalSegmentContinuation -/
namespace OAI

section

noncomputable section
open Set Metric
namespace HyperbolicObstruction
variable {X : Type*} [MetricSpace X] [CompactSpace X]

omit [CompactSpace X] in
lemma UniformLocalCATZero.mono {r s : ℝ} (h : UniformLocalCATZero (X:=X) r) (hs : s≤r) :
    UniformLocalCATZero (X:=X) s := fun x => by
  obtain ⟨U,hU,hcat⟩ := h x
  exact ⟨U,(ball_subset_ball hs).trans hU,hcat⟩

/-- Uniform endpoint continuation of every actual local metric geodesic. -/
theorem IsLocalSegment.continuation {α : ℝ → X} {A r : ℝ}
    (hα : IsLocalSegment α A) (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r)
    (g : IsGeodesic X) {a b : X} (ha : dist a (α 0)≤r/2000)
    (hb : dist b (α 1)≤r/2000) :
    ∃ β : ℝ → X, ∃ B : ℝ, IsLocalSegment β B ∧ β 0=a ∧ β 1=b ∧
      ∀ t ∈ Icc (0:ℝ) 1, dist (α t) (β t)≤
        (1-t)*dist (α 0) a+t*dist (α 1) b := by
  obtain ⟨ε,hε,hd⟩ := hα.local_dist
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2/ε) (10000*(A+1)/r))
  let N := n+1
  have hN : 0<N := by dsimp [N]; omega
  have hNr : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have hlarge : 2/ε<(N:ℝ) := by dsimp [N]; push_cast; linarith [(le_max_left (2/ε) (10000*(A+1)/r)).trans_lt hn]
  have he : 2/(N:ℝ)<ε := (div_lt_iff₀ hNr).mpr (by have := (div_lt_iff₀ hε).mp hlarge; nlinarith)
  have hA : A/(N:ℝ)<r/10000 := by
    have hh : 10000*(A+1)/r<(N:ℝ) := by dsimp [N]; push_cast; linarith [(le_max_right (2/ε) (10000*(A+1)/r)).trans_lt hn]
    have hh' := (div_lt_iff₀ hr).mp hh
    apply (div_lt_iff₀ hNr).mpr
    nlinarith
  let τ : ℕ → ℝ := fun i => (i:ℝ)/N
  have hτ (i : ℕ) (hi : i≤N) : τ i ∈ Icc (0:ℝ) 1 :=
    ⟨by dsimp [τ]; positivity,(div_le_one hNr).mpr (by exact_mod_cast hi)⟩
  have hτ0 : τ 0=0 := by simp [τ]
  have hτN : τ N=1 := by simp [τ,ne_of_gt hNr]
  have hτdiff (i j : ℕ) : |τ i-τ j|=|(i:ℝ)-(j:ℝ)|/N := by
    dsimp [τ]; rw [←sub_div,abs_div,abs_of_pos hNr]
  let q : Fin (n+2) → X := fun i => α (τ i)
  have hqd (i j : ℕ) (hi : i≤N) (hj : j≤N) (hij : |(i:ℝ)-(j:ℝ)|≤2) :
      dist (α (τ i)) (α (τ j))=(|(i:ℝ)-(j:ℝ)|/N)*A := by
    rw [hd _ (hτ i hi) _ (hτ j hj) (by rw [hτdiff]; exact (div_le_div_of_nonneg_right hij hNr.le).trans_lt he),hτdiff]
  have hstep (i : ℕ) (hi : i<N) : dist (α (τ i)) (α (τ (i+1)))=A/N := by
    rw [hqd i (i+1) (by omega) (by omega) (by push_cast; rw [show (i:ℝ)-((i:ℝ)+1)= -1 by ring]; norm_num)]
    push_cast
    rw [show (i:ℝ)-((i:ℝ)+1)= -1 by ring]
    norm_num; ring
  have hdouble (i : ℕ) (hi : i+2≤N) : dist (α (τ i)) (α (τ (i+2)))=2*A/N := by
    rw [hqd i (i+2) (by omega) hi (by push_cast; rw [show (i:ℝ)-((i:ℝ)+2)= -2 by ring]; norm_num)]
    push_cast
    rw [show (i:ℝ)-((i:ℝ)+2)= -2 by ring]
    norm_num; ring
  let ρ := r/100
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hcρ : UniformLocalCATZero (X:=X) ρ := hc.mono (by dsimp [ρ]; linarith)
  have hnear : ∀ i : Fin n,
      dist (q (FiniteMidpointFixedPoint.left i)) (q (FiniteMidpointFixedPoint.center i))<ρ/10 ∧
      dist (q (FiniteMidpointFixedPoint.right i)) (q (FiniteMidpointFixedPoint.center i))<ρ/10 := by
    intro i
    change dist (α (τ i)) (α (τ (i.val+1)))<ρ/10 ∧ dist (α (τ (i.val+2))) (α (τ (i.val+1)))<ρ/10
    rw [hstep i (by dsimp [N]; omega),dist_comm (α (τ (i.val+2))),show i.val+2=(i.val+1)+1 by omega,
      hstep (i.val+1) (by dsimp [N]; have := i.isLt; omega)]
    dsimp [ρ]; constructor <;> linarith
  have hmid : ∀ i : Fin n, q (FiniteMidpointFixedPoint.center i)=
      g.midpoint (q (FiniteMidpointFixedPoint.left i)) (q (FiniteMidpointFixedPoint.right i)) := by
    intro i
    change α (τ (i.val+1))=g.midpoint (α (τ i)) (α (τ (i.val+2)))
    have hi : i.val+2≤N := by dsimp [N]; have := i.isLt; omega
    have h0 := hstep i (by omega)
    have h1 := hstep (i.val+1) (by omega)
    have h2 := hdouble i hi
    apply hcρ.eq_midpoint_of_dist g (o:=α (τ (i.val+1)))
    · rw [mem_ball,h0]; dsimp [ρ]; linarith
    · rw [mem_ball,dist_comm]; change dist (α (τ (i.val+1))) (α (τ ((i.val+1)+1)))<ρ/3
      rw [h1]; dsimp [ρ]; linarith
    · exact mem_ball_self (by positivity)
    · rw [h0,h2]; ring
    · change dist (α (τ (i.val+1))) (α (τ ((i.val+1)+1)))=_
      rw [h1,h2]; ring
  obtain ⟨p,hp,hpm⟩ := LocalPolygonContinuation.exists_stationary hρ hcρ g q hnear hmid
    (a:=a) (b:=b) (by change dist a (α (τ 0))≤ρ/20; rw [hτ0]; dsimp [ρ]; linarith)
    (by change dist b (α (τ N))≤ρ/20; rw [hτN]; dsimp [ρ]; linarith)
  let P : ℕ → X := fun i => p ⟨min i N,by dsimp [N]; omega⟩
  have hP (i : ℕ) (hi : i≤N) : P i=p ⟨i,by dsimp [N] at hi; omega⟩ := by
    dsimp [P]; congr; exact min_eq_left hi
  have hcloseP (i : ℕ) (hi : i≤N) : dist (P i) (α (τ i))≤r/2000 := by
    rw [hP i hi]
    have hh := hp.2.2 (⟨i,by dsimp [N] at hi; omega⟩ : Fin (n+2))
    change dist (p ⟨i,_⟩) (α (τ i))≤ρ/20 at hh
    dsimp [ρ] at hh; linarith
  have hshort (i : ℕ) (hi : i<N) : dist (P i) (P (i+1))<r/500 := by
    have hh := dist_triangle4 (P i) (α (τ i)) (α (τ (i+1))) (P (i+1))
    rw [hstep i hi,dist_comm (α (τ (i+1)))] at hh
    linarith [hcloseP i (by omega),hcloseP (i+1) (by omega)]
  have hpm' (i : ℕ) (hi : i+2≤N) : P (i+1)=g.midpoint (P i) (P (i+2)) := by
    rw [hP (i+1) (by omega),hP i (by omega),hP (i+2) hi]
    exact hpm ⟨i,by dsimp [N] at hi; omega⟩
  let β := SegmentChain.unitCurve hN P (StationaryInterpolation.edge g P)
  have hβ : IsLocalSegment β ((N:ℝ)*dist (P 0) (P 1)) :=
    StationaryInterpolation.isLocalSegment g hc hN P (fun i hi => (hshort i hi).trans (by linarith)) hpm'
  have hβ0 : β 0=a := by
    dsimp only [β]
    rw [SegmentChain.unitCurve_zero hN P _ (fun i _ => StationaryInterpolation.edge_spec g P i),hP 0 (by omega)]
    exact hp.1
  have hβ1 : β 1=b := by
    dsimp only [β]
    rw [SegmentChain.unitCurve_one hN P _ (fun i _ => StationaryInterpolation.edge_spec g P i),hP N le_rfl]
    exact hp.2.1
  have hclose : ∀ t ∈ Icc (0:ℝ) 1, dist (α t) (β t)<r/10 := by
    intro t ht
    have hNt : (N:ℝ)*t ∈ Icc (0:ℝ) N := ⟨mul_nonneg hNr.le ht.1,by nlinarith [ht.2]⟩
    obtain ⟨i,hi⟩ := SegmentChain.interval_cover hN hNt
    have hai : |t-τ i|≤1/(N:ℝ) := by
      apply (le_div_iff₀ hNr).mpr
      calc
        |t-τ i| *(N:ℝ)=|(t-τ i)*(N:ℝ)| := by rw [abs_mul,abs_of_pos hNr]
        _=|(N:ℝ)*t-(i:ℝ)| := by congr 1; dsimp [τ]; field_simp
        _≤1 := abs_le.mpr ⟨by linarith [hi.1],by linarith [hi.2]⟩
    have had : dist (α t) (α (τ i))≤A/N := by
      have hh := hα.dist_le ht (hτ i (Nat.le_of_lt i.isLt))
      apply hh.trans
      convert mul_le_mul_of_nonneg_right hai hα.nonneg using 1; ring
    have hbp : dist (P i) (β t)≤dist (P i) (P (i.val+1)) := by
      change dist (P i) (SegmentChain.curve hN P (StationaryInterpolation.edge g P) ((N:ℝ)*t))≤_
      rw [SegmentChain.curve_eq hN P _ (fun i _ => StationaryInterpolation.edge_spec g P i) i hi,
        (StationaryInterpolation.edge_spec g P i).dist_from_source ⟨by linarith [hi.1],by linarith [hi.2]⟩]
      nlinarith [dist_nonneg (x:=P i) (y:=P (i.val+1)),hi.1,hi.2]
    have hh := dist_triangle4 (α t) (α (τ i)) (P i) (β t)
    rw [dist_comm (α (τ i)) (P i)] at hh
    linarith [hcloseP i (Nat.le_of_lt i.isLt),hshort i i.isLt]
  refine ⟨β,_,hβ,hβ0,hβ1,?_⟩
  intro t ht
  simpa only [hβ0,hβ1] using hα.close_chord hβ hr hc g hclose t ht

end HyperbolicObstruction
end
end

end OAI

/-! ## UniformMetricCover -/
namespace OAI

section

/-! Uniform short exact lifts and uniform local metric preservation produce
an actual topological covering, with no assumed covering-space producer. -/
noncomputable section
open Set Metric
namespace HyperbolicObstruction
variable {E X : Type*} [MetricSpace E] [MetricSpace X]

structure UniformMetricCoverData (p : E → X) (r : ℝ) : Prop where
  positive : 0<r
  local_dist : ∀ a b, dist a b<4*r → dist (p a) (p b)=dist a b
  short_lift : ∀ a y, dist y (p a)<r → ∃ b, p b=y ∧ dist b a=dist y (p a)

namespace UniformMetricCoverData
variable {p : E → X} {r : ℝ} (h : UniformMetricCoverData p r)
include h

lemma continuous : Continuous p := by
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨min r ε,lt_min h.positive hε,fun b hb => ?_⟩
  rw [h.local_dist b a (by linarith [(lt_min_iff.mp hb).1,h.positive])]
  exact (lt_min_iff.mp hb).2

lemma nearby_unique {a b : E} (hab : dist a b<4*r) (he : p a=p b) : a=b := by
  apply dist_eq_zero.mp
  rw [←h.local_dist a b hab,he,dist_self]

lemma discrete_fiber (x : X) : DiscreteTopology (p ⁻¹' {x}) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro a
  apply Metric.isOpen_iff.mpr
  intro b hb
  have he : b=a := mem_singleton_iff.mp hb
  subst b
  refine ⟨r,h.positive,?_⟩
  intro b hb
  apply mem_singleton_iff.mpr
  apply Subtype.ext
  apply h.nearby_unique (by have hh : dist b.val a.val<r := hb; linarith [h.positive])
  exact b.property.trans a.property.symm

abbrev U (x : X) := ball x (r/4)
abbrev F (x : X) := p ⁻¹' ({x} : Set X)
abbrev V (x : X) := p ⁻¹' U (r:=r) x

lemma recenter_exists (x : X) (a : V (p:=p) (r:=r) x) :
    ∃ b : F (p:=p) x, dist b.val a.val=dist (p a.val) x := by
  obtain ⟨b,hb,hba⟩ := h.short_lift a.val x (by
    have hh : dist (p a.val) x<r/4 := a.property
    rw [dist_comm]; linarith [h.positive])
  exact ⟨⟨b,hb⟩,by rw [hba,dist_comm]⟩

def recenter (x : X) (a : V (p:=p) (r:=r) x) : F (p:=p) x := (h.recenter_exists x a).choose
lemma recenter_dist (x : X) (a : V (p:=p) (r:=r) x) :
    dist (h.recenter x a).val a.val=dist (p a.val) x := (h.recenter_exists x a).choose_spec

lemma recenter_eq {x : X} (a b : V (p:=p) (r:=r) x) (hab : dist a b<r) :
    h.recenter x a=h.recenter x b := by
  apply Subtype.ext
  apply h.nearby_unique
  · have hh := dist_triangle4 (h.recenter x a).val a.val b.val (h.recenter x b).val
    rw [h.recenter_dist,dist_comm b.val _,h.recenter_dist] at hh
    have ha : dist (p a.val) x<r/4 := a.property
    have hb : dist (p b.val) x<r/4 := b.property
    change dist a.val b.val<r at hab
    linarith [h.positive]
  · exact (h.recenter x a).property.trans (h.recenter x b).property.symm

lemma recenter_continuous (x : X) : Continuous (h.recenter x) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨r,h.positive,fun b hb => ?_⟩
  rw [h.recenter_eq b a hb,dist_self]
  exact hε

lemma out_exists (x : X) (a : F (p:=p) x) (y : U (r:=r) x) :
    ∃ b : V (p:=p) (r:=r) x, p b.val=y.val ∧ dist b.val a.val=dist y.val x := by
  have hy : dist y.val x<r/4 := y.property
  obtain ⟨b,hb,hba⟩ := h.short_lift a.val y.val (by rw [a.property]; linarith [h.positive])
  refine ⟨⟨b,by change p b ∈ U (r:=r) x; rw [hb]; exact y.property⟩,hb,?_⟩
  have hae : p a.val=x := a.property
  simpa only [hae] using hba

def out (x : X) (a : F (p:=p) x) (y : U (r:=r) x) : V (p:=p) (r:=r) x :=
  (h.out_exists x a y).choose
lemma out_proj (x : X) (a : F (p:=p) x) (y : U (r:=r) x) : p (h.out x a y).val=y.val :=
  (h.out_exists x a y).choose_spec.1
lemma out_dist (x : X) (a : F (p:=p) x) (y : U (r:=r) x) :
    dist (h.out x a y).val a.val=dist y.val x := (h.out_exists x a y).choose_spec.2

lemma out_isometry (x : X) (a : F (p:=p) x) : Isometry (h.out x a) := by
  apply Isometry.of_dist_eq
  intro y z
  have hh := dist_triangle (h.out x a y).val a.val (h.out x a z).val
  rw [h.out_dist,dist_comm a.val _,h.out_dist] at hh
  have hy : dist y.val x<r/4 := y.property
  have hz : dist z.val x<r/4 := z.property
  change dist (h.out x a y).val (h.out x a z).val=dist y.val z.val
  rw [←h.local_dist _ _ (by linarith [h.positive]),h.out_proj,h.out_proj]

lemma out_recenter (x : X) (a : V (p:=p) (r:=r) x) :
    h.out x (h.recenter x a) ⟨p a.val,a.property⟩=a := by
  apply Subtype.ext
  apply h.nearby_unique
  · have hh := dist_triangle (h.out x (h.recenter x a) ⟨p a.val,a.property⟩).val (h.recenter x a).val a.val
    rw [h.out_dist,h.recenter_dist] at hh
    have ha : dist (p a.val) x<r/4 := a.property
    linarith [h.positive]
  · exact h.out_proj _ _ _

lemma recenter_out (x : X) (a : F (p:=p) x) (y : U (r:=r) x) :
    h.recenter x (h.out x a y)=a := by
  apply Subtype.ext
  apply h.nearby_unique
  · have hh := dist_triangle (h.recenter x (h.out x a y)).val (h.out x a y).val a.val
    rw [h.recenter_dist,h.out_proj,h.out_dist] at hh
    have hy : dist y.val x<r/4 := y.property
    linarith [h.positive]
  · exact (h.recenter x (h.out x a y)).property.trans a.property.symm

def homeomorph (x : X) : V (p:=p) (r:=r) x ≃ₜ U (r:=r) x × F (p:=p) x := by
  letI : DiscreteTopology (F (p:=p) x) := h.discrete_fiber x
  exact
  { toFun := fun a => (⟨p a.val,a.property⟩,h.recenter x a)
    invFun := fun q => h.out x q.2 q.1
    left_inv := h.out_recenter x
    right_inv := fun ⟨y,a⟩ => Prod.ext (Subtype.ext (h.out_proj x a y)) (h.recenter_out x a y)
    continuous_toFun := ((h.continuous.comp continuous_subtypeVal).subtype_mk _).prodMk (h.recenter_continuous x)
    continuous_invFun := continuous_prod_of_discrete_right.mpr (fun a => (h.out_isometry x a).continuous) }

lemma isCoveringMap : IsCoveringMap p := by
  intro x
  refine ⟨h.discrete_fiber x,U (r:=r) x,mem_ball_self (by linarith [h.positive]),isOpen_ball,
    isOpen_ball.preimage h.continuous,h.homeomorph x,?_⟩
  intro a
  rfl

end UniformMetricCoverData
end HyperbolicObstruction
end
end

end OAI

/-! ## LocalGeodesicCover -/
namespace OAI

section

/-! The space of genuine local geodesics based at a point, with its uniform
function-space topology. The endpoint map is a produced covering map. -/
noncomputable section
open Set Metric
open scoped unitInterval Topology
namespace HyperbolicObstruction
variable {X : Type*} [MetricSpace X]

lemma IsLocalSegment.congr {α β : ℝ → X} {A : ℝ} (h : IsLocalSegment α A)
    (he : EqOn α β (Icc 0 1)) : IsLocalSegment β A := by
  refine ⟨h.nonneg,h.continuousOn.congr (fun t ht => (he ht).symm),?_⟩
  obtain ⟨ε,hε,hd⟩ := h.local_dist
  exact ⟨ε,hε,fun s hs t ht hst => by rw [←he hs,←he ht]; exact hd s hs t ht hst⟩

namespace LocalGeodesic

def extend (γ : C(I,X)) (t : ℝ) : X := γ (projIcc 0 1 zero_le_one t)
@[simp] lemma extend_coe (γ : C(I,X)) (t : I) : extend γ t=γ t := by simp [extend]
lemma extend_mem (γ : C(I,X)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : extend γ t=γ ⟨t,ht⟩ := by
  simp only [extend,projIcc_of_mem zero_le_one ht]
@[simp] lemma extend_zero (γ : C(I,X)) : extend γ 0=γ 0 := by simpa using extend_coe γ 0
@[simp] lemma extend_one (γ : C(I,X)) : extend γ 1=γ 1 := by simpa using extend_coe γ 1

end LocalGeodesic

def LocalGeodesic (o : X) := {γ : C(I,X) // γ 0=o ∧ ∃ L : ℝ, IsLocalSegment (LocalGeodesic.extend γ) L}

namespace LocalGeodesic
variable {o : X}
instance : MetricSpace (LocalGeodesic o) := inferInstanceAs (MetricSpace (Subtype _))
instance : CoeFun (LocalGeodesic o) (fun _ => I → X) := ⟨fun γ => γ.val⟩

lemma start (γ : LocalGeodesic o) : γ 0=o := γ.property.1

def length (γ : LocalGeodesic o) : ℝ := γ.property.2.choose
lemma localSegment (γ : LocalGeodesic o) : IsLocalSegment (extend γ.val) γ.length := γ.property.2.choose_spec
lemma length_nonneg (γ : LocalGeodesic o) : 0≤γ.length := γ.localSegment.nonneg

def endpoint (γ : LocalGeodesic o) : X := γ 1
lemma endpoint_lipschitz : LipschitzWith 1 (@endpoint X _ o) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change dist (a.val (1:I)) (b.val (1:I)) ≤ (1:ℝ)*dist a.val b.val
  simpa only [one_mul] using ContinuousMap.dist_apply_le_dist (f:=a.val) (g:=b.val) (1:I)
lemma endpoint_continuous : Continuous (@endpoint X _ o) := endpoint_lipschitz.continuous

@[ext] lemma ext {a b : LocalGeodesic o} (he : ∀ t, a t=b t) : a=b :=
  Subtype.ext (ContinuousMap.ext he)

def ofReal {α : ℝ → X} {A : ℝ} (h : IsLocalSegment α A) (h0 : α 0=o) : LocalGeodesic o :=
  ⟨⟨fun t => α t,continuousOn_iff_continuous_domRestrict.mp h.continuousOn⟩,h0,A,h.congr (fun t ht => by change α t = α ((projIcc 0 1 zero_le_one t : I) : ℝ); rw [projIcc_of_mem zero_le_one ht])⟩
@[simp] lemma ofReal_apply {α : ℝ → X} {A : ℝ} (h : IsLocalSegment α A) (h0 : α 0=o) (t : I) : ofReal h h0 t=α t := rfl
lemma ofReal_length {α : ℝ → X} {A : ℝ} (h : IsLocalSegment α A) (h0 : α 0=o) :
    (ofReal h h0).length=A := by
  apply (ofReal h h0).localSegment.length_unique
  exact h.congr (fun t ht => by change α t = α ((projIcc 0 1 zero_le_one t : I) : ℝ); rw [projIcc_of_mem zero_le_one ht])

def constant (o : X) : LocalGeodesic o := ofReal (α:=fun _ => o)
  ⟨le_rfl,continuousOn_const,1,by norm_num,by intro s hs t ht hst; simp⟩ rfl
@[simp] lemma constant_apply (o : X) (t : I) : constant o t=o := rfl
instance : Nonempty (LocalGeodesic o) := ⟨constant o⟩

lemma close_isometry {r : ℝ} (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)
    {a b : LocalGeodesic o} (hab : dist a b<r/10) : dist (endpoint a) (endpoint b)=dist a b := by
  apply le_antisymm (by simpa only [NNReal.coe_one,one_mul] using endpoint_lipschitz.dist_le_mul a b)
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro t
  have hh := a.localSegment.close_chord b.localSegment hr hc g
    (fun u hu => by rw [extend_mem _ hu,extend_mem _ hu]; exact (ContinuousMap.dist_apply_le_dist (⟨u,hu⟩:I)).trans_lt hab) t t.property
  simp only [extend_coe,extend_zero,extend_one,a.start,b.start,dist_self,mul_zero,zero_add] at hh
  exact hh.trans (by change (t:ℝ)*dist (a 1) (b 1)≤dist (a 1) (b 1); nlinarith [t.property.2,dist_nonneg (x:=a 1) (y:=b 1)])

variable [CompactSpace X]
lemma short_lift {r : ℝ} (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X)
    (a : LocalGeodesic o) (y : X) (hy : dist y (endpoint a)<r/2000) :
    ∃ b : LocalGeodesic o, endpoint b=y ∧ dist b a=dist y (endpoint a) := by
  obtain ⟨β,B,hβ,hβ0,hβ1,hclose⟩ := a.localSegment.continuation hr hc g
    (a:=o) (b:=y) (by rw [extend_zero,a.start,dist_self]; positivity) (by simpa [endpoint] using hy.le)
  let b : LocalGeodesic o := ofReal hβ hβ0
  have hb1 : endpoint b=y := hβ1
  have hba : dist b a≤dist y (endpoint a) := by
    apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro t
    have hh := hclose t t.property
    simp only [extend_coe,extend_zero,extend_one,a.start,dist_self,mul_zero,zero_add] at hh
    change dist (β t) (a t)≤_
    rw [dist_comm]
    apply hh.trans
    rw [dist_comm (a 1) y]
    change (t:ℝ)*dist y (a 1)≤dist y (a 1)
    nlinarith [t.property.2,dist_nonneg (x:=y) (y:=a 1)]
  refine ⟨b,hb1,le_antisymm hba ?_⟩
  rw [←hb1]
  exact by simpa using endpoint_lipschitz.dist_le_mul b a

lemma coverData {r : ℝ} (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X) :
    UniformMetricCoverData (@endpoint X _ o) (r/2000) := by
  refine ⟨by positivity,fun a b hab => close_isometry hr hc g (by linarith),short_lift hr hc g⟩

lemma isCoveringMap {r : ℝ} (hr : 0<r) (hc : UniformLocalCATZero (X:=X) r) (g : IsGeodesic X) :
    IsCoveringMap (@endpoint X _ o) := (coverData hr hc g).isCoveringMap

end LocalGeodesic
end HyperbolicObstruction
end
end

end OAI

/-! ## LocalGeodesicContraction -/
namespace OAI

section

noncomputable section
open Set Metric
open scoped unitInterval Topology
namespace HyperbolicObstruction.LocalGeodesic
variable {X : Type*} [MetricSpace X] {o : X}

def initial (s : I) (a : LocalGeodesic o) : LocalGeodesic o :=
  ofReal (a.localSegment.reparam (s:=0) (t:=s) (by norm_num) s.property)
    (by simpa using a.start)

@[simp] lemma prefix_apply (s t : I) (a : LocalGeodesic o) :
    initial s a t = a (t*s) := by
  change extend a.val ((1-(t:ℝ))*0+(t:ℝ)*s)=a (t*s)
  simp only [mul_zero,zero_add]
  exact extend_coe a.val (t*s)
@[simp] lemma prefix_zero (a : LocalGeodesic o) : initial 0 a=constant o := by
  ext t
  simp [a.start]
@[simp] lemma prefix_one (a : LocalGeodesic o) : initial 1 a=a := by
  ext t
  simp
@[simp] lemma endpoint_prefix (s : I) (a : LocalGeodesic o) : endpoint (initial s a)=a s := by
  simp [endpoint]
@[simp] lemma length_prefix (s : I) (a : LocalGeodesic o) : (initial s a).length=(s:ℝ)*a.length := by
  rw [initial,ofReal_length]
  simp [abs_of_nonneg s.property.1]

lemma prefix_continuous : Continuous (fun q : I × LocalGeodesic o => initial q.1 q.2) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun data : (I × LocalGeodesic o) × I => initial data.1.1 data.1.2 data.2)
  simp only [prefix_apply]
  exact continuous_eval.comp ((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).prodMk (continuous_snd.mul (continuous_fst.comp continuous_fst)))

def contraction : (ContinuousMap.const (LocalGeodesic o) (constant o)).Homotopy (ContinuousMap.id _) :=
  ⟨⟨fun q => initial q.1 q.2,prefix_continuous⟩,prefix_zero,prefix_one⟩

instance : ContractibleSpace (LocalGeodesic o) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨constant o,⟨contraction.symm⟩⟩

end HyperbolicObstruction.LocalGeodesic
end
end

end OAI
