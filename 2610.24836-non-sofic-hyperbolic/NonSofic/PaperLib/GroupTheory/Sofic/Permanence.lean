/-
Adapted from Google DeepMind, PaperLib, Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/c7d2ccac2252417a1f0333e2fd45dbbc3eb2f823/PaperLib/GroupTheory/Sofic/Permanence.lean
Selected declarations and reduced imports.
-/
module

public import NonSofic.PaperLib.GroupTheory.Sofic.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public section

open scoped Pointwise symmDiff

/-! ### Subgroup, product, local, and residual permanence (`thm:sofic-basic-permanence`) -/

namespace Group

section InjectiveAndLocal

/-- Soficity passes along injective group homomorphisms $\iota : G \hookrightarrow H$. -/
theorem IsSofic.of_injective {G H : Type*} [Group G] [Group H] (hH : Group.IsSofic H)
    {ι : G →* H} (hι : Function.Injective ι) : Group.IsSofic G := by
  classical
  rw [Group.isSofic_iff] at hH ⊢
  intro F ε hε
  obtain ⟨n, σ, hσ⟩ := hH (F.image ι) hε
  rw [Group.isSoficApprox_iff] at hσ
  rcases hσ with ⟨hn, h1, hmul, hfree⟩
  refine ⟨n, σ ∘ ι, (Group.isSoficApprox_iff F ε (σ ∘ ι)).mpr ⟨hn, by simp [h1], ?_, ?_⟩⟩
  · intro g hg h hh
    simpa only [Function.comp_apply, map_mul] using
      hmul (ι g) (Finset.mem_image_of_mem ι hg) (ι h) (Finset.mem_image_of_mem ι hh)
  · intro g hg hne
    exact hfree (ι g) (Finset.mem_image_of_mem ι hg)
      (fun h0 ↦ hne (hι (h0.trans ι.map_one.symm)))

/-- Every subgroup of a sofic group is sofic. -/
theorem IsSofic.subgroup {G : Type*} [Group G] (hG : Group.IsSofic G) (K : Subgroup G) :
    Group.IsSofic K :=
  hG.of_injective K.subtype_injective

/-- Local subgroup criterion: if every finitely generated subgroup of $G$ is sofic, then $G$ is
sofic. -/
theorem isSofic_of_forall_fg_subgroup {G : Type*} [Group G]
    (h : ∀ K : Subgroup G, K.FG → Group.IsSofic K) : Group.IsSofic G := by
  classical
  rw [Group.isSofic_iff]
  intro F ε hε
  let K : Subgroup G := Subgroup.closure (F : Set G)
  have hKfg : K.FG := Subgroup.isMulFG_iff.mpr ⟨F, rfl⟩
  have hFK : ∀ g ∈ F, g ∈ K := fun g hg ↦ Subgroup.subset_closure hg
  let emb : {x // x ∈ F} ↪ K :=
    ⟨fun x ↦ ⟨x.val, hFK x.val x.property⟩,
      fun x y hxy ↦ Subtype.ext (congrArg (Subtype.val : K → G) hxy)⟩
  let F_K : Finset K := F.attach.map emb
  obtain ⟨n, σ₀, hσ₀⟩ := (Group.isSofic_iff K).mp (h K hKfg) F_K hε
  rw [Group.isSoficApprox_iff] at hσ₀
  rcases hσ₀ with ⟨hn, h1, hmul, hfree⟩
  let σ : G → Equiv.Perm (Fin n) := fun g ↦ if hg : g ∈ K then σ₀ ⟨g, hg⟩ else 1
  have hσ_mem {g : G} (hg : g ∈ K) : σ g = σ₀ ⟨g, hg⟩ := by simp only [σ, hg, ↓reduceDIte]
  have hσ1 : σ 1 = 1 := (hσ_mem K.one_mem).trans h1
  refine ⟨n, σ, (Group.isSoficApprox_iff F ε σ).mpr ⟨hn, hσ1, ?_, ?_⟩⟩
  · intro g hg f hf
    have hgK : g ∈ K := hFK g hg
    have hfK : f ∈ K := hFK f hf
    have hgFK : (⟨g, hgK⟩ : K) ∈ F_K := Finset.mem_map.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩
    have hfFK : (⟨f, hfK⟩ : K) ∈ F_K := Finset.mem_map.mpr ⟨⟨f, hf⟩, Finset.mem_attach _ _, rfl⟩
    rw [hσ_mem hgK, hσ_mem hfK, hσ_mem (K.mul_mem hgK hfK)]
    exact hmul ⟨g, hgK⟩ hgFK ⟨f, hfK⟩ hfFK
  · intro g hg hne
    have hgK : g ∈ K := hFK g hg
    have hgFK : (⟨g, hgK⟩ : K) ∈ F_K := Finset.mem_map.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩
    rw [hσ_mem hgK]
    exact hfree ⟨g, hgK⟩ hgFK (fun h0 ↦ hne (congrArg Subtype.val h0))

end InjectiveAndLocal

end Group

namespace Subgroup

/-- Every subgroup $K \le G$ of a sofic group $G$ inherits `Group.IsSofic`. -/
instance instIsSofic {G : Type*} [Group G] [Group.IsSofic G] (K : Subgroup G) :
    Group.IsSofic K :=
  Group.IsSofic.subgroup inferInstance K

end Subgroup

namespace MulEquiv

/-- Soficity pulls back across any group isomorphism $e : G \simeq^* H$. -/
theorem isSofic {G H : Type*} [Group G] [Group H] (e : G ≃* H) (hH : Group.IsSofic H) :
    Group.IsSofic G :=
  hH.of_injective (ι := e.toMonoidHom) e.injective

/-- Isomorphic groups are simultaneously sofic or non-sofic. -/
theorem isSofic_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsSofic G ↔ Group.IsSofic H :=
  ⟨e.symm.isSofic, e.isSofic⟩

end MulEquiv

namespace Group

section ProductsAndFinite

/-- The binary direct product $G \times H$ of two sofic groups is sofic. -/
theorem IsSofic.prod {G H : Type*} [Group G] [Group H]
    (hG : Group.IsSofic G) (hH : Group.IsSofic H) : Group.IsSofic (G × H) := by
  classical
  rw [Group.isSofic_iff] at hG hH ⊢
  intro F ε hε
  let F_G : Finset G := insert 1 (F.image Prod.fst)
  let F_H : Finset H := insert 1 (F.image Prod.snd)
  obtain ⟨m, σG, hσG⟩ := hG F_G (half_pos hε)
  obtain ⟨n, σH, hσH⟩ := hH F_H (half_pos hε)
  rw [Group.isSoficApprox_iff] at hσG hσH
  rcases hσG with ⟨hm, hG1, hGmul, hGfree⟩
  rcases hσH with ⟨hn, hH1, hHmul, hHfree⟩
  let σ : G × H → Equiv.Perm (Fin (m * n)) := fun p ↦ Equiv.Perm.finTensor (σG p.1) (σH p.2)
  have hσ1 : σ 1 = 1 := by simp [σ, hG1, hH1]
  refine ⟨m * n, σ, (Group.isSoficApprox_iff F ε σ).mpr ⟨Nat.mul_pos hm hn, hσ1, ?_, ?_⟩⟩
  · intro p₁ hp₁ p₂ hp₂
    have hp₁G : p₁.1 ∈ F_G := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst hp₁)
    have hp₂G : p₂.1 ∈ F_G := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst hp₂)
    have hp₁H : p₁.2 ∈ F_H := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd hp₁)
    have hp₂H : p₂.2 ∈ F_H := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd hp₂)
    have hcomp :
        (σ p₁ * σ p₂)⁻¹ * σ (p₁ * p₂) =
          Equiv.Perm.finTensor ((σG p₁.1 * σG p₂.1)⁻¹ * σG (p₁.1 * p₂.1))
            ((σH p₁.2 * σH p₂.2)⁻¹ * σH (p₁.2 * p₂.2)) := by
      dsimp only [σ]
      rw [← Equiv.Perm.finTensor_mul, Equiv.Perm.finTensor_inv, ← Equiv.Perm.finTensor_mul]
      rfl
    rw [hcomp, Equiv.Perm.permTrace_finTensor hm hn]
    set a := ((σG p₁.1 * σG p₂.1)⁻¹ * σG (p₁.1 * p₂.1)).permTrace
    set b := ((σH p₁.2 * σH p₂.2)⁻¹ * σH (p₁.2 * p₂.2)).permTrace
    have ha_lt : 1 - a < ε / 2 := hGmul p₁.1 hp₁G p₂.1 hp₂G
    have hb_lt : 1 - b < ε / 2 := hHmul p₁.2 hp₁H p₂.2 hp₂H
    have ha_nn : 0 ≤ a := Equiv.Perm.permTrace_nonneg _
    have ha_le : a ≤ 1 := Equiv.Perm.permTrace_le_one _
    have hb_le : b ≤ 1 := Equiv.Perm.permTrace_le_one _
    nlinarith
  · intro p hp hne
    dsimp only [σ]
    rw [Equiv.Perm.permTrace_finTensor hm hn]
    by_cases h1 : p.1 = 1
    · have h2 : p.2 ≠ 1 := fun h2 ↦ hne (Prod.ext h1 h2)
      have hpH : p.2 ∈ F_H := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd hp)
      have hb : (σH p.2).permTrace < ε / 2 := hHfree p.2 hpH h2
      have ha : (σG p.1).permTrace ≤ 1 := Equiv.Perm.permTrace_le_one _
      have hb_nn : 0 ≤ (σH p.2).permTrace := Equiv.Perm.permTrace_nonneg _
      nlinarith
    · have hpG : p.1 ∈ F_G := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst hp)
      have ha : (σG p.1).permTrace < ε / 2 := hGfree p.1 hpG h1
      have hb : (σH p.2).permTrace ≤ 1 := Equiv.Perm.permTrace_le_one _
      have ha_nn : 0 ≤ (σG p.1).permTrace := Equiv.Perm.permTrace_nonneg _
      have hb_nn : 0 ≤ (σH p.2).permTrace := Equiv.Perm.permTrace_nonneg _
      nlinarith

/-- Binary direct products of sofic groups inherit `Group.IsSofic`. -/
instance instIsSoficProd {G H : Type*} [Group G] [Group H] [Group.IsSofic G] [Group.IsSofic H] :
    Group.IsSofic (G × H) :=
  IsSofic.prod inferInstance inferInstance

/-- Every finite group is sofic, witnessed by its left regular permutation action on itself. -/
theorem isSofic_of_finite.{u} (G : Type u) [Group G] [Finite G] : Group.IsSofic G := by
  classical
  cases nonempty_fintype G
  rw [Group.isSofic_iff_forall_exists_fintype_card_lt.{u, u}]
  intro F ε hε
  let f : G → Equiv.Perm G := MulAction.toPerm
  have hf1 : f 1 = 1 := by ext x; simp [f]
  refine ⟨G, inferInstance, inferInstance, ⟨1⟩, f, hf1, fun g _ h _ ↦ ?_, fun g _ hne ↦ ?_⟩
  · have hempty : (Finset.univ.filter fun x : G ↦ (f g * f h) x ≠ f (g * h) x) = ∅ := by
      ext x; simp [f, mul_assoc]
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact hε
  · have hempty : (Finset.univ.filter fun x : G ↦ f g x = x) = ∅ := by
      ext x; simp [f, hne]
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact hε

/-- Every finite group is an instance of `Group.IsSofic`. -/
instance (priority := 100) instIsSoficOfFinite (G : Type*) [Group G] [Finite G] :
    Group.IsSofic G :=
  isSofic_of_finite G

/-- Any finite indexed direct product $\prod_{i \in \iota} G_i$ of sofic groups is sofic. -/
theorem IsSofic.pi {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
    (hG : ∀ i, Group.IsSofic (G i)) : Group.IsSofic (∀ i, G i) := by
  classical
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, Group.IsSofic (∀ i : s, G i.val) by
    let e : (∀ i, G i) ≃* (∀ i : (Finset.univ : Finset ι), G i.val) :=
      { toFun := fun f i ↦ f i.val
        invFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact e.isSofic (this Finset.univ)
  intro s
  induction s using Finset.induction_on with
  | empty => exact isSofic_of_finite _
  | @insert a s ha ih =>
    let e : (∀ i : (insert a s : Finset ι), G i.val) ≃* G a × (∀ i : s, G i.val) :=
      { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
          fun i ↦ f ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
        invFun := fun p i ↦ if h : i.val = a then h.symm ▸ p.1 else p.2 ⟨i.val,
          (Finset.mem_insert.mp i.property).resolve_left h⟩
        left_inv := fun f ↦ by
          ext ⟨i, hi⟩
          by_cases h : i = a
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨x, f⟩ ↦ by
          refine Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ ?_)
          simp [ne_of_mem_of_not_mem hi ha]
        map_mul' := fun _ _ ↦ Prod.ext rfl rfl }
    exact e.isSofic ((hG a).prod ih)

/-- Finite indexed direct products of sofic groups inherit `Group.IsSofic`. -/
instance instIsSoficPi {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, Group.IsSofic (G i)] : Group.IsSofic (∀ i, G i) :=
  IsSofic.pi fun _ ↦ inferInstance

end ProductsAndFinite

section ResidualSoficity

universe u v

/-- **Residual soficity**: if every nontrivial element $g \in G \setminus \{1\}$ has nontrivial
image under some group homomorphism $\psi : G \to Q$ into a sofic group $Q$, then $G$ is sofic. -/
theorem isSofic_of_forall_ne_one_exists_monoidHom {G : Type u} [Group G]
    (h : ∀ g : G, g ≠ 1 →
      ∃ (Q : Type v) (instQ : Group Q), @Group.IsSofic Q instQ ∧ ∃ ψ : G →* Q, ψ g ≠ 1) :
    Group.IsSofic G := by
  classical
  rw [Group.isSofic_iff]
  intro F ε hε
  let S : Finset G := F.erase 1
  choose Q hQ1 using fun x : S ↦ h x.val (Finset.ne_of_mem_erase x.property)
  choose instQ hQ2 using hQ1
  let instQx : ∀ x : S, Group (Q x) := instQ
  have hQsofic : ∀ x : S, Group.IsSofic (Q x) := fun x ↦ (hQ2 x).1
  choose ψ hψ using fun x : S ↦ (hQ2 x).2
  let P : Type (max u v) := ∀ x : S, Q x
  have hPsofic : Group.IsSofic P := IsSofic.pi hQsofic
  let Ψ : G →* P := MonoidHom.pi ψ
  obtain ⟨n, σP, hσP⟩ := (Group.isSofic_iff P).mp hPsofic (F.image Ψ) hε
  rw [Group.isSoficApprox_iff] at hσP
  rcases hσP with ⟨hn, h1, hmul, hfree⟩
  refine ⟨n, σP ∘ Ψ, (Group.isSoficApprox_iff F ε (σP ∘ Ψ)).mpr ⟨hn, by simp [h1], ?_, ?_⟩⟩
  · intro g hg g' hg'
    simpa only [Function.comp_apply, map_mul] using
      hmul (Ψ g) (Finset.mem_image_of_mem Ψ hg) (Ψ g') (Finset.mem_image_of_mem Ψ hg')
  · intro g hg hne
    have hgS : g ∈ S := Finset.mem_erase.mpr ⟨hne, hg⟩
    have hΨne : Ψ g ≠ 1 := fun h0 ↦ hψ ⟨g, hgS⟩ (congrFun h0 ⟨g, hgS⟩)
    exact hfree (Ψ g) (Finset.mem_image_of_mem Ψ hg) hΨne

/-- Every residually finite group is residually sofic and therefore sofic. -/
theorem isSofic_of_residuallyFinite (G : Type u) [Group G] [Group.ResiduallyFinite G] :
    Group.IsSofic G := by
  refine isSofic_of_forall_ne_one_exists_monoidHom.{u, u} fun g hg ↦ ?_
  obtain ⟨N, hgN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g hg
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  refine ⟨G ⧸ N.toSubgroup, inferInstance, isSofic_of_finite _, QuotientGroup.mk' N.toSubgroup, ?_⟩
  rwa [QuotientGroup.mk'_apply, ne_eq, QuotientGroup.eq_one_iff]

/-- Every residually finite group is an instance of `Group.IsSofic`. -/
instance (priority := 100) instIsSoficOfResiduallyFinite (G : Type*) [Group G]
    [Group.ResiduallyFinite G] : Group.IsSofic G :=
  isSofic_of_residuallyFinite G

end ResidualSoficity

end Group
