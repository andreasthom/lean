module
public import Mathlib

@[expose] public noncomputable section
namespace NonSofic

/-- Keep the kernel from enumerating finite types during unification. -/
def size (n : ℕ) := Classical.choose (show ∃ m, m = n from ⟨n,rfl⟩)
theorem size_eq (n : ℕ) : size n = n :=
  Classical.choose_spec (show ∃ m, m = n from ⟨n,rfl⟩)
def r : ℕ := size (10^6)
def h : ℕ := 3 * 10^11
def q : ℕ := size 90000000000000000000001
theorem q_val : q = 90000000000000000000001 := size_eq _
theorem r_val : r = 1000000 := size_eq _
def s : ℕ := (q-1)/10

theorem q_eq : q = h^2 + 1 := by norm_num [h,q_val]
theorem rq : r < q := by rw [r_val,q_val]; decide
theorem r_pos : 0 < r := by rw [r_val]; decide
theorem q_prime : q.Prime := by
  rw [q_val]
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 11)
    (factorization := [(2,22),(3,2),(5,22)])
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro f (rfl | rfl | rfl) <;> norm_num
  · decide +kernel

instance : Fact q.Prime := ⟨q_prime⟩
instance : NeZero r := ⟨r_pos.ne'⟩

abbrev K := ZMod q
abbrev P := Fin 5 → K
abbrev U := Fin r
def S : Finset K := Finset.univ.filter (fun t => t.val < s)
/-- Use a noncomputable presentation so that normalization cannot enumerate the grid. -/
theorem grid_exists : ∃ T : Finset P, T = Fintype.piFinset (fun _ => S) := ⟨_,rfl⟩
def I : Finset P := Classical.choose grid_exists
theorem I_eq : I = Fintype.piFinset (fun _ => S) := Classical.choose_spec grid_exists
def J : Finset P := Finset.univ.filter fun i => i 0 ≠ -1

theorem card_S : S.card = s := by
  have hs : s < q := by norm_num [s,q_val]
  let f : Fin s → K := fun i => i.val
  have hv (i : Fin s) : (f i).val = i.val := ZMod.val_natCast_of_lt (i.isLt.trans hs)
  have he : S = Finset.univ.image f := by
    ext x
    rw [S, Finset.mem_filter, Finset.mem_image]
    constructor
    · exact fun hx => ⟨⟨x.val,hx.2⟩,Finset.mem_univ _,ZMod.natCast_zmod_val x⟩
    · rintro ⟨i,_,rfl⟩
      exact ⟨Finset.mem_univ _, by rw [hv]; exact i.isLt⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    rw [← hv i, ← hv j, hij]
  rw [he,Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]

theorem mem_I {i : P} : i ∈ I ↔ ∀ a, i a ∈ S := by simp [I_eq]
set_option maxRecDepth 4096 in
theorem I_sub : I ⊆ J := by
  rw [I_eq]
  unfold J S
  simp only [Finset.subset_iff, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i hi he
  specialize hi 0
  have hc := hi
  have hn : (-1 : ZMod q).val = q-1 := by
    have aux (n : ℕ) (hn : 0 < n) : (-1 : ZMod n).val = n-1 := by
      cases n with
      | zero => omega
      | succ k => exact ZMod.val_neg_one k
    exact aux q q_prime.pos
  rw [he,hn] at hc
  exact (by norm_num [s,q_val] : ¬ q - 1 < s) hc

theorem retained (x : P) (hx : x ∈ I) : x ∈ J := by
  have hh : ∀ i : P, i ∈ I → i ∈ J := Finset.subset_iff.mp I_sub
  exact hh x hx

theorem card_I : I.card = s^5 := by simp [I_eq,Fintype.card_piFinset,card_S]
theorem card_P : Fintype.card P = q^5 := by simp [P,K,ZMod.card]
theorem card_J : J.card = (q-1)*q^4 := by
  let T : Fin 5 → Finset K := fun a => if a = 0 then Finset.univ.erase (-1) else Finset.univ
  have he : J = Fintype.piFinset T := by
    ext x
    simp [Fintype.mem_piFinset, T, J]
    constructor
    · intro hx a; by_cases ha : a = 0 <;> simp [ha,hx]
    · intro hx; simpa using hx 0
  rw [he, Fintype.card_piFinset, Fin.prod_univ_succ]
  simp [T,ZMod.card,Finset.card_erase_of_mem,K]

end NonSofic
