module
public import NonSofic.Obstruction
public import NonSofic.Sofic

@[expose] public noncomputable section
namespace NonSofic

abbrev Face := Σ x : P, (inc x) × U × U
abbrev Box := I × U × U × U × U

theorem sum_degree : (∑ x : P, ((inc x).card:ℝ)) = ((q:ℝ)-1)*q^5 - (s:ℝ)^5 := by
  have h (x : P) : ((inc x).card:ℝ) = ((q:ℝ)-1) - (if x ∈ I then (1:ℝ) else 0) := by
    rw [inc_card]; split <;> norm_num [q_val]
  simp_rw [h]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,card_P,nsmul_eq_mul,
    ← Finset.sum_filter,Finset.sum_const]
  simp [card_I,mul_comm]

theorem triangles (z : ℝ) :
    (∑ x, ∑ _i : inc x, ∑ _u : U, ∑ _v : U, z) =
    ((q-1:ℝ)*q^5-(s:ℝ)^5)*r^2*z := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul]
  rw [← Finset.sum_mul,sum_degree]
  ring

theorem quantitative {n : ℕ} (hn : 0 < n) (A : Middle (Sym n)) (L : Left (Sym n))
    (R : Right (Sym n)) (ε : ℝ) (he : 0 < ε) (he' : ε < 5 / 10^37)
    (ht : ∀ x i u v, dH (tri A L R x i u v) 1 ≤ 3*ε)
    (hb : ∀ i : I, ∀ a b c d, a ≠ b → c ≠ d →
      (fixCount (rect (A i.val) a b c d) : ℝ) ≤ 6*ε*n) : False := by
  have hd : defect A L R ≤ ((q-1:ℝ)*q^5-(s:ℝ)^5)*r^2*(3*ε) := by
    rw [← triangles]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ht x i u v
  have hl : lambdaSum A ≤ (s:ℝ)^5*(6*ε) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      avg_le (A (i : I).val) hn (6*ε) (hb i)
    simpa [lambdaSum,card_I] using hh
  have h := (obstruction A L R hn).trans
    (add_le_add hd (mul_le_mul_of_nonneg_left hl (by positivity)))
  have ht' : (q:ℝ)^5/5 ≤ 3*(r:ℝ)^2*q^6*ε := by
    linarith only [h,show 0 ≤ (r:ℝ)^2*(q:ℝ)^5*ε by positivity,
      show 0 ≤ (r:ℝ)^2*(s:ℝ)^5*ε by positivity]
  norm_num [q_val,r_val] at ht'
  linarith only [he',ht']

variable {G : Type} [Group G] (A : Middle G) (L : Left G) (R : Right G)

def faceWord : Face → Word G
  | ⟨x,i,u,v⟩ => [(R x v (kr x i u),true),(A i.val u v,false),(L x u (jl x i v),false)]
def boxWord : Box → Word G
  | ⟨i,a,b,c,d⟩ => [(A i.val a d,true),(A i.val b d,false),
    (A i.val b c,true),(A i.val a c,false)]

theorem not_sofic (ht : ∀ x i u v, tri A L R x i u v = 1)
    (hb : ∀ i : I, ∀ a b c d, a ≠ b → c ≠ d → rect (A i.val) a b c d ≠ 1) :
    ¬ Sofic G := by
  classical
  intro hs
  let F := insert (1:G) ((Finset.univ.biUnion fun t => needed (faceWord A L R t)) ∪
    (Finset.univ.biUnion fun b => needed (boxWord A b)))
  let ε : ℝ := 10^(-37:ℤ)
  have he : 0 < ε := by positivity
  obtain ⟨n,hn,φ,h1,hm,hs'⟩ := hs F (Finset.mem_insert_self _ _) ε he
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have mul : ∀ a ∈ F, ∀ b ∈ F, a*b ∈ F → err (φ a * φ b) (φ (a*b)) ≤ ε*n := by
    intro a ha b hba hab
    exact ((div_lt_iff₀ hn').mp (hm a ha b hba hab)).le
  apply quantitative hn (fun i a b => φ (A i a b)) (fun x u j => φ (L x u j))
    (fun x v k => φ (R x v k)) ε he (by norm_num [ε])
  · intro x i u v
    let t : Face := ⟨x,i,u,v⟩
    have hw : needed (faceWord A L R t) ⊆ F := fun _ hz =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,hz⟩))
    have h := prefix_error φ h1 F _ mul _ hw
    have hh : readWord id (faceWord A L R t) = 1 := by
      simpa [t,faceWord,tri,readWord,letter] using ht x i u v
    rw [hh,h1] at h
    rw [dH,div_le_iff₀ hn']
    simpa [cost,signs,List.countP_cons,readWord,letter,t,faceWord,tri,err,mul_assoc] using h
  · intro i a b c d hab hcd
    let t : Box := ⟨i,a,b,c,d⟩
    have hw : needed (boxWord A t) ⊆ F := fun _ hz =>
      Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,hz⟩))
    have h := prefix_error φ h1 F _ mul _ hw
    have hne : readWord id (boxWord A t) ≠ 1 := by
      simpa [t,boxWord,readWord,letter,rect] using hb i a b c d hab hcd
    have sep := (div_lt_iff₀ hn').mp (hs' _ (hw (last_mem _)) hne)
    have hval := (fixed_transfer _ _).trans (add_le_add sep.le h)
    have hc : cost (boxWord A t) = 5 := rfl
    rw [hc] at hval
    have eq : ε*n + (↑(5:ℕ):ℝ)*(ε*n) = 6*ε*n := by norm_num; ring
    rw [eq] at hval
    simpa [t,boxWord,readWord,letter,rect] using hval

end NonSofic
