module
public import NonSofic.Parameters
public import NonSofic.Rank

@[expose] public noncomputable section
namespace NonSofic
open OAI.Release075
section Coordinates
variable {k : Type} [Field k]
local notation "V" => Fin 5 → k

def label (x : V) (a : k) : V :=
  ![a, x 1 + a*x 0, x 2 + (x 1 + a*x 0)*x 0, x 3 + a*x 1, x 4 + a*x 2]

def point (l : V) (t : k) : V :=
  ![t, l 1 - l 0*t, l 2 - l 1*t, l 3 - l 0*(l 1-l 0*t), l 4-l 0*(l 2-l 1*t)]

@[simp] theorem label_zero (x : V) (a : k) : label x a 0 = a := rfl
@[simp] theorem point_zero (l : V) (t : k) : point l t 0 = t := rfl

theorem label_point (l : V) (t : k) : label (point l t) (l 0) = l := by
  funext j; fin_cases j <;> simp [label,point]

theorem point_label (x : V) (a : k) : point (label x a) (x 0) = x := by
  funext j; fin_cases j <;> simp [label,point]

def matching : (Fin 5 → k) ≃ (Fin 5 → k) where
  toFun x := label x (x 0)
  invFun l := point l (l 0)
  left_inv x := point_label x _
  right_inv l := label_point l _

def line (i : V) : k → (Fin 5 → k) := point (matching i)
def through (x : V) (a : k) : V := matching.symm (label x a)
@[simp] theorem line_mark (i : V) : line i (i 0) = i := point_label i _
@[simp] theorem through_mark (x : V) : through x (x 0) = x := point_label x _
@[simp] theorem through_zero (x : V) (a : k) : through x a 0 = a := rfl
theorem line_inj (i : V) : Function.Injective (line i) :=
  fun _ _ he => congrFun he 0
theorem through_inj (x : V) : Function.Injective (through x) :=
  fun _ _ he => congrFun he 0

theorem on_iff (x i : V) : through x (i 0) = i ↔ x ∈ Set.range (line i) := by
  constructor
  · intro hx
    refine ⟨x 0, ?_⟩
    have he : label x (i 0) = matching i := by
      exact (matching.apply_symm_apply _).symm.trans (congrArg matching hx)
    rw [line, he.symm, point_label]
  · rintro ⟨t,rfl⟩
    unfold through line
    change matching.symm (label (point (matching i) t) (matching i 0)) = i
    rw [label_point, Equiv.symm_apply_apply]

def dir (l : V) : V := ![1, -l 0, -l 1, l 0 ^ 2, l 0*l 1]

theorem affine (i : V) (t : k) :
    line i t = fun j => line i 0 j + t * dir (matching i) j := by
  funext j; fin_cases j <;> simp [line,point,dir] <;> ring

theorem distinct : Function.Injective (fun i : Fin 5 → k => Set.range (line i)) := by
  intro i j he
  have hall (t : k) : line i t = line j t := by
    change Set.range (line i) = Set.range (line j) at he
    have hm : line i t ∈ Set.range (line j) := by rw [← he]; exact ⟨t,rfl⟩
    obtain ⟨u,hu⟩ := hm
    have hut : u = t := congrFun hu 0
    subst u; exact hu.symm
  apply matching.injective
  have h0 := hall 0
  have h1 := hall 1
  unfold line point at h0 h1
  have h := fun a => congrFun h0 a
  have g := congrFun h1 1
  have h1' := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp at g h1' h2 h3 h4
  have ha : matching i 0 = matching j 0 := by rw [h1'] at g; exact sub_right_inj.mp g
  rw [ha,h1'] at h3
  rw [ha,h2] at h4
  funext a
  fin_cases a
  · exact ha
  · exact h1'
  · exact h2
  · exact sub_left_inj.mp h3
  · exact sub_left_inj.mp h4

end Coordinates

def raw (x : P) := (Finset.univ.erase (-1 : K)).image (through x)
def puncture {α : Type} [DecidableEq α] (D T : Finset α) (x : α) : Finset α :=
  if x ∈ D then T.erase x else T
theorem puncture_mem {α : Type} [DecidableEq α] (D T : Finset α) (x i : α) :
    i ∈ puncture D T x ↔ i ∈ T ∧ (i ∈ D → x ≠ i) := by
  by_cases hx : x ∈ D <;> by_cases he : x = i
  · subst i; simp [puncture,hx]
  · simp [puncture,hx,he,Ne.symm he]
  · subst i; simp [puncture,hx]
  · simp [puncture,hx,he]

theorem puncture_size {α : Type} [DecidableEq α] (D T : Finset α) (x : α) (hx : x ∈ D → x ∈ T) :
    (puncture D T x).card = if x ∈ D then T.card - 1 else T.card := by
  unfold puncture
  split
  · exact Finset.card_erase_of_mem (hx ‹_›)
  · rfl

def inc (x : P) := puncture I (raw x) x

theorem mem_raw (x i : P) : i ∈ raw x ↔ i ∈ J ∧ through x (i 0) = i := by
  simp only [raw, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
    J, Finset.mem_filter, true_and]
  constructor
  · rintro ⟨a,ha,rfl⟩; simp [ha]
  · exact fun h => ⟨i 0,h⟩

theorem mem_inc (x i : P) : i ∈ inc x ↔ i ∈ J ∧ through x (i 0) = i ∧ (i ∈ I → x ≠ i) := by
  rw [inc, puncture_mem, mem_raw, and_assoc]

theorem count_image {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (a : α) (f : α → β) (hf : Function.Injective f) :
    ((Finset.univ.erase a).image f).card = Fintype.card α - 1 := by
  rw [Finset.card_image_of_injective _ hf,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]

theorem inc_card (x : P) : (inc x).card = if x ∈ I then q-2 else q-1 := by
  have hc : (raw x).card = q-1 := by
    exact (count_image (-1 : K) (through x) (through_inj x)).trans
      (congrArg (fun n => n-1) (ZMod.card q))
  have hm : x ∈ I → x ∈ raw x := fun hx => (mem_raw x x).mpr ⟨retained x hx,through_mark x⟩
  rw [inc,puncture_size I (raw x) x hm,hc]
  rfl

def sx (x : P) := if x ∈ I then h-1 else h
def tx (x : P) := if x ∈ I then h+1 else h
theorem sizes (p : Prop) [Decidable p] :
    r ≤ (if p then h-1 else h) ∧ r ≤ (if p then h+1 else h) ∧
    (if p then q-2 else q-1) = (if p then h-1 else h)*(if p then h+1 else h) := by
  split <;> norm_num [q_val,r_val,h]

theorem hsx (x : P) : r ≤ sx x := (sizes (x ∈ I)).1
theorem htx (x : P) : r ≤ tx x := (sizes (x ∈ I)).2.1
instance (x : P) : NeZero (sx x) := ⟨(r_pos.trans_le (hsx x)).ne'⟩
instance (x : P) : NeZero (tx x) := ⟨(r_pos.trans_le (htx x)).ne'⟩

def block (x : P) : CartesianBlock P r where
  s := sx x
  t := tx x
  hs := hsx x
  ht := htx x
  spos := r_pos.trans_le (hsx x)
  tpos := r_pos.trans_le (htx x)
  labels := inc x
  coordinates := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,inc_card,Fintype.card_prod,ZMod.card,ZMod.card]
    exact (sizes (x ∈ I)).2.2)

end NonSofic
