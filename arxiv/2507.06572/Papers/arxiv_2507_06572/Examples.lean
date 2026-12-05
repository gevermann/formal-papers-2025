module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajlaxmi Mukherjee, Tuhin Manna, Kamalika
   Chakraborty, Sujit Kumar Sardar, "On Union of Regular Near-rings", arXiv:2507.06572,
   https://arxiv.org/abs/2507.06572. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Papers.arxiv_2507_06572.MainTheorems

/-!
# Examples of Multiplicatively Regular GLCR Seminearrings and Semirings

This module formalizes Examples 2.5 and 2.6 of Rajlaxmi Mukherjee, Tuhin Manna, Kamalika
Chakraborty, and Sujit Kumar Sardar, *On Union of Regular Near-rings* (`arXiv:2507.06572`),
including the properties of the auxiliary reducts $T$ and $L$, the semiring instances on $L$ and
$S \subset L \times M_2(\mathbb{R})$, and the identification of the non-regular component
near-rings with $\mathcal{H}^+$-classes via Remark 2.7.

## Main declarations

- `Ex25T`, `ex25T_isGLCR_and_isMulRegular`, `ex25T_not_leftDistribClass`, `ex25T_not_isGRCR`,
  `mat2RightIdeal`, `Ex25S`, `ex25S₁`, `ex25S₂`, `ex25S₃`, `ex25_isGLCR_and_isMulRegular`,
  `ex25S₁_eq_greensHClass`, `ex25_not_isRegularNearRing_S₁`,
  `ex25_not_forall_isRegularNearRing_greensHClass`: Example 2.5, exhibiting a GLCR multiplicatively
  regular right-distributive seminearring
  $S = S_1 \cup S_2 \cup S_3 \subset T \times M_2(\mathbb{R})$ whose $\mathcal{H}^+$-class
  $S_1 = \mathcal{H}^+_{(u, 0)} = \{u, c\} \times I$ is not a regular near-ring.
- `Ex26L`, `ex26L_isMulRegular`, `Ex26S`, `ex26T₁`, `ex26T₂`, `ex26_isGLCR_isGRCR_and_isMulRegular`,
  `ex26T₁_eq_greensHClass`, `ex26_not_isRegularNearRing_T₁`,
  `ex26_not_forall_isRegularNearRing_greensHClass`: Example 2.6, exhibiting a GLCR and GRCR
  multiplicatively regular semiring $S = T_1 \cup T_2 \subset L \times M_2(\mathbb{R})$ whose
  $\mathcal{H}^+$-class $T_1 = \mathcal{H}^+_{(\alpha, 0)} = \{\alpha\} \times I$ is not a
  regular near-ring.

## Source correspondence

- `Union_of_regular_near-rings_Mukherjee_Manna_Sardar.tex`
  (`arXiv:2507.06572`):
  - Example 2.5:
    `ex25T_isGLCR_and_isMulRegular`, `ex25T_not_leftDistribClass`, `ex25T_not_isGRCR`,
    `ex25_isGLCR_and_isMulRegular`, `ex25S₁_eq_greensHClass`, `ex25_not_isRegularNearRing_S₁`,
    `ex25_not_forall_isRegularNearRing_greensHClass`.
  - Example 2.6:
    `ex26L_isMulRegular`, `ex26_isGLCR_isGRCR_and_isMulRegular`, `ex26T₁_eq_greensHClass`,
    `ex26_not_isRegularNearRing_T₁`, `ex26_not_forall_isRegularNearRing_greensHClass`.
-/

public section

namespace Papers.arxiv_2507_06572

section MatrixHelpers

/-- Top-row matrix $\begin{pmatrix} a & b \\ 0 & 0 \end{pmatrix} \in M_2(\mathbb{R})$. -/
def mat2Top (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else 0

/-- Bottom-left elementary matrix $\begin{pmatrix} 0 & 0 \\ r & 0 \end{pmatrix}
in $M_2(\mathbb{R})$. -/
def mat2BotLeft (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then r else 0

/-- General $2 \times 2$ real matrix from its four entries. -/
def mat2Of (p q r s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then p else q) else (if j = 0 then r else s)

/-- The right ideal
$I = \left\{\begin{pmatrix} a & b \\ 0 & 0 \end{pmatrix} : a, b \in \mathbb{R}\right\}$
of $M_2(\mathbb{R})$ used in Examples 2.5 and 2.6. -/
def mat2RightIdeal : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {M | M 1 0 = 0 ∧ M 1 1 = 0}

lemma mat2Top_mem_rightIdeal (a b : ℝ) : mat2Top a b ∈ mat2RightIdeal :=
  ⟨rfl, rfl⟩

lemma mat2RightIdeal_zero_mem : (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ mat2RightIdeal := ⟨rfl, rfl⟩

lemma eq_mat2Top_of_mem_rightIdeal {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ mat2RightIdeal) :
    M = mat2Top (M 0 0) (M 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2Top, hM.1, hM.2]

lemma mat2RightIdeal_add_mem {X Y : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X ∈ mat2RightIdeal) (hY : Y ∈ mat2RightIdeal) :
    X + Y ∈ mat2RightIdeal := by
  refine ⟨?_, ?_⟩ <;> simp [hX.1, hX.2, hY.1, hY.2]

lemma mat2RightIdeal_neg_mem {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X ∈ mat2RightIdeal) :
    -X ∈ mat2RightIdeal := by
  refine ⟨?_, ?_⟩ <;> simp [hX.1, hX.2]

lemma mat2RightIdeal_mul_right {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X ∈ mat2RightIdeal)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    X * M ∈ mat2RightIdeal := by
  refine ⟨?_, ?_⟩ <;> simp [Matrix.mul_apply, hX.1, hX.2]

lemma mat2Top_mul_top_mul_top (a b : ℝ) (ha : a ≠ 0) :
    mat2Top a b * mat2Top a⁻¹ 0 * mat2Top a b = mat2Top a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat2Top, Matrix.mul_apply, ha]

lemma mat2Top_mul_botLeft_mul_top (a b : ℝ) (hb : b ≠ 0) :
    mat2Top a b * mat2BotLeft b⁻¹ * mat2Top a b = mat2Top a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat2Top, mat2BotLeft, Matrix.mul_apply, Fin.sum_univ_two, hb]

lemma mat2Top_nilpotent_square (D : Matrix (Fin 2) (Fin 2) ℝ) (hD : D ∈ mat2RightIdeal) :
    mat2Top 0 1 * D * mat2Top 0 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat2Top, Matrix.mul_apply, Fin.sum_univ_two, hD.1]

/-- The matrix ring $M_2(\mathbb{R})$ is von Neumann regular. -/
lemma matrix2_isRegular (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, A * B * A = A := by
  have hA_eq : A = mat2Of (A 0 0) (A 0 1) (A 1 0) (A 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hA_eq]
  generalize A 0 0 = p, A 0 1 = q, A 1 0 = r, A 1 1 = s
  by_cases hd : p * s - q * r ≠ 0
  · have hd' : s * p - r * q ≠ 0 := by
      intro h
      apply hd
      calc p * s - q * r = s * p - r * q := by ring
        _ = 0 := h
    refine ⟨mat2Of (s / (p * s - q * r)) (-q / (p * s - q * r))
      (-r / (p * s - q * r)) (p / (p * s - q * r)), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat2Of, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hd]; ring
    · field_simp [hd]; ring
    · field_simp [hd']; ring
    · field_simp [hd']; ring
  · push Not at hd
    have hdet : p * s = q * r := sub_eq_zero.mp hd
    by_cases hp : p ≠ 0
    · refine ⟨mat2Of p⁻¹ 0 0 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · simp [mat2Of, Matrix.mul_apply, Fin.sum_univ_two, hp]
      · simp [mat2Of, Matrix.mul_apply, Fin.sum_univ_two, hp]
      · simp [mat2Of, Matrix.mul_apply, Fin.sum_univ_two, hp]
      · suffices r * p⁻¹ * q = s by
          simpa [mat2Of, Matrix.mul_apply, Fin.sum_univ_two] using this
        calc r * p⁻¹ * q = p⁻¹ * (q * r) := by ring
          _ = p⁻¹ * (p * s) := by rw [hdet]
          _ = s := by field_simp [hp]
    · push Not at hp
      subst hp
      by_cases hq : q ≠ 0
      · refine ⟨mat2Of 0 0 q⁻¹ 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j
        · simp [mat2Of, Matrix.mul_apply, Fin.sum_univ_two, hq]
        · simp [mat2Of, Matrix.mul_apply, Fin.sum_univ_two, hq]
        · suffices (0 : ℝ) = r by
            simpa [mat2Of, Matrix.mul_apply, Fin.sum_univ_two] using this
          calc (0 : ℝ) = q⁻¹ * (0 * s) := by ring
            _ = q⁻¹ * (q * r) := by rw [hdet]
            _ = r := by field_simp [hq]
        · simp [mat2Of, Matrix.mul_apply, Fin.sum_univ_two, hq]
      · push Not at hq
        subst hq
        by_cases hr : r ≠ 0
        · refine ⟨mat2Of 0 r⁻¹ 0 0, ?_⟩
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [mat2Of, Matrix.mul_apply, Fin.sum_univ_two, hr]
        · push Not at hr
          subst hr
          by_cases hs : s ≠ 0
          · refine ⟨mat2Of 0 0 0 s⁻¹, ?_⟩
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [mat2Of, Matrix.mul_apply, Fin.sum_univ_two, hs]
          · push Not at hs
            subst hs
            refine ⟨0, ?_⟩
            ext i j
            fin_cases i <;> fin_cases j <;> simp [mat2Of]

end MatrixHelpers

section Example25

/-- The four-element seminearring $T = \{u, a, b, c\}$ of Example 2.5, whose additive reduct is
the full
transformation semigroup $\mathcal{T}_2$ on two elements and whose multiplication is left-zero
($x * y = x$). -/
inductive Ex25T
  | u
  | a
  | b
  | c
  deriving DecidableEq

/-- Addition on $T = \{u, a, b, c\}$ given by the Cayley table in Example 2.5. -/
def Ex25T.add : Ex25T → Ex25T → Ex25T
  | .u, x => x
  | .a, _ => .a
  | .b, _ => .b
  | .c, .u => .c
  | .c, .a => .b
  | .c, .b => .a
  | .c, .c => .u

instance : Add Ex25T where
  add := Ex25T.add

instance : Mul Ex25T where
  mul x _ := x

instance : AddSemigroup Ex25T where
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

instance : Semigroup Ex25T where
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

instance : RightDistribClass Ex25T where
  right_distrib x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- The four-element seminearring $T = \{u, a, b, c\}$ of Example 2.5 is GLCR and
multiplicatively regular. -/
theorem ex25T_isGLCR_and_isMulRegular : IsGLCR Ex25T ∧ IsMulRegular Ex25T :=
  ⟨⟨fun x ↦ ⟨x, by cases x <;> rfl, rfl⟩,
    fun x ↦ ⟨x, by cases x <;> rfl, rfl, rfl⟩⟩, fun x ↦ ⟨x, rfl⟩⟩

/-- The four-element seminearring $T = \{u, a, b, c\}$ of Example 2.5 is not
left-distributive. -/
theorem ex25T_not_leftDistribClass : ¬ LeftDistribClass Ex25T := by
  intro h
  have hdist : Ex25T.c * (Ex25T.u + Ex25T.a) = Ex25T.c * Ex25T.u + Ex25T.c * Ex25T.a :=
    h.left_distrib Ex25T.c Ex25T.u Ex25T.a
  cases hdist

/-- The four-element seminearring $T = \{u, a, b, c\}$ of Example 2.5 is not GRCR. -/
theorem ex25T_not_isGRCR : ¬ IsGRCR Ex25T := by
  rintro ⟨_, hgrcr⟩
  obtain ⟨x, hx1, _, hx3⟩ := hgrcr .c
  cases x
  · cases hx1
  · cases hx1
  · cases hx1
  · cases hx3

lemma ex25T_add_mem_uc {x y : Ex25T} (hx : x = .u ∨ x = .c) (hy : y = .u ∨ y = .c) :
    x + y = .u ∨ x + y = .c := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

lemma ex25T_add_eq_uc_imp {x y : Ex25T} (h : x + y = .u ∨ x + y = .c) :
    (x = .u ∨ x = .c) ∧ (y = .u ∨ y = .c) := by
  cases x <;> cases y <;> simp_all [HAdd.hAdd, Add.add, Ex25T.add]

/-- Carrier type of the seminearring $S = S_1 \cup S_2 \cup S_3 \subset T \times M_2(\mathbb{R})$
in Example 2.5, where $S_1 = \{u, c\} \times I$, $S_2 = \{a\} \times M_2(\mathbb{R})$, and
$S_3 = \{b\} \times M_2(\mathbb{R})$. -/
@[ext]
structure Ex25S where
  /-- First coordinate in $T = \{u, a, b, c\}$. -/
  fst : Ex25T
  /-- Second coordinate in $M_2(\mathbb{R})$. -/
  snd : Matrix (Fin 2) (Fin 2) ℝ
  /-- Membership condition ensuring $S_1 = \{u, c\} \times I$. -/
  mem : (fst = .u ∨ fst = .c) → snd ∈ mat2RightIdeal

instance : Add Ex25S where
  add x y :=
    { fst := x.fst + y.fst
      snd := x.snd + y.snd
      mem := fun huc ↦ by
        obtain ⟨hx, hy⟩ := ex25T_add_eq_uc_imp huc
        exact mat2RightIdeal_add_mem (x.mem hx) (y.mem hy) }

instance : Mul Ex25S where
  mul x y :=
    { fst := x.fst * y.fst
      snd := x.snd * y.snd
      mem := fun huc ↦ mat2RightIdeal_mul_right (x.mem huc) y.snd }

instance : AddSemigroup Ex25S where
  add_assoc x y z :=
    Ex25S.ext (add_assoc x.fst y.fst z.fst) (add_assoc x.snd y.snd z.snd)

instance : Semigroup Ex25S where
  mul_assoc x y z :=
    Ex25S.ext (mul_assoc x.fst y.fst z.fst) (mul_assoc x.snd y.snd z.snd)

instance : RightDistribClass Ex25S where
  right_distrib x y z :=
    Ex25S.ext (right_distrib x.fst y.fst z.fst) (right_distrib x.snd y.snd z.snd)

/-- Component $S_1 = \{u, c\} \times I \subset S$. -/
def ex25S₁ : Set Ex25S := {p | p.fst = .u ∨ p.fst = .c}

/-- Component $S_2 = \{a\} \times M_2(\mathbb{R}) \subset S$. -/
def ex25S₂ : Set Ex25S := {p | p.fst = .a}

/-- Component $S_3 = \{b\} \times M_2(\mathbb{R}) \subset S$. -/
def ex25S₃ : Set Ex25S := {p | p.fst = .b}

lemma isSubNearRing_ex25S₁ : IsSubNearRing ex25S₁ where
  nonempty := ⟨⟨.u, 0, fun _ ↦ ⟨rfl, rfl⟩⟩, Or.inl rfl⟩
  add_mem hx hy := ex25T_add_mem_uc hx hy
  mul_mem hx _ := hx
  exists_zero := by
    refine ⟨⟨.u, 0, fun _ ↦ ⟨rfl, rfl⟩⟩, Or.inl rfl, ?_, ?_⟩
    · intro x hx
      constructor
      · apply Ex25S.ext
        · rcases hx with hxu | hxc
          · simp [HAdd.hAdd, Add.add, Ex25T.add, hxu]
          · simp [HAdd.hAdd, Add.add, Ex25T.add, hxc]
        · exact zero_add x.snd
      · apply Ex25S.ext
        · rcases hx with hxu | hxc
          · simp [HAdd.hAdd, Add.add, Ex25T.add, hxu]
          · simp [HAdd.hAdd, Add.add, Ex25T.add, hxc]
        · exact add_zero x.snd
    · intro x hx
      refine ⟨⟨x.fst, -x.snd, fun huc ↦ mat2RightIdeal_neg_mem (x.mem huc)⟩, hx, ?_, ?_⟩
      · apply Ex25S.ext
        · rcases hx with hxu | hxc
          · simp [HAdd.hAdd, Add.add, Ex25T.add, hxu]
          · simp [HAdd.hAdd, Add.add, Ex25T.add, hxc]
        · exact add_neg_cancel x.snd
      · apply Ex25S.ext
        · rcases hx with hxu | hxc
          · simp [HAdd.hAdd, Add.add, Ex25T.add, hxu]
          · simp [HAdd.hAdd, Add.add, Ex25T.add, hxc]
        · exact neg_add_cancel x.snd

lemma isSubNearRing_ex25S₂ : IsSubNearRing ex25S₂ where
  nonempty := ⟨⟨.a, 0, fun h ↦ by rcases h with h | h <;> cases h⟩, rfl⟩
  add_mem {x _} hx _ := by
    change (x + _).fst = Ex25T.a
    have hx' : x.fst = Ex25T.a := hx
    simp [HAdd.hAdd, Add.add, Ex25T.add, hx']
  mul_mem hx _ := hx
  exists_zero := by
    refine ⟨⟨.a, 0, fun h ↦ by rcases h with h | h <;> cases h⟩, rfl, ?_, ?_⟩
    · intro x hx
      have hx' : x.fst = Ex25T.a := hx
      constructor
      · exact Ex25S.ext (by change Ex25T.a + x.fst = x.fst; rw [hx']; rfl) (zero_add x.snd)
      · exact Ex25S.ext (by change x.fst + Ex25T.a = x.fst; rw [hx']; rfl) (add_zero x.snd)
    · intro x hx
      have hx' : x.fst = Ex25T.a := hx
      refine ⟨⟨.a, -x.snd, fun h ↦ by rcases h with h | h <;> cases h⟩, rfl, ?_, ?_⟩
      · exact Ex25S.ext (by change x.fst + Ex25T.a = Ex25T.a; rw [hx']; rfl) (add_neg_cancel x.snd)
      · exact Ex25S.ext (by change Ex25T.a + x.fst = Ex25T.a; rw [hx']; rfl) (neg_add_cancel x.snd)

lemma isSubNearRing_ex25S₃ : IsSubNearRing ex25S₃ where
  nonempty := ⟨⟨.b, 0, fun h ↦ by rcases h with h | h <;> cases h⟩, rfl⟩
  add_mem {x _} hx _ := by
    change (x + _).fst = Ex25T.b
    have hx' : x.fst = Ex25T.b := hx
    simp [HAdd.hAdd, Add.add, Ex25T.add, hx']
  mul_mem hx _ := hx
  exists_zero := by
    refine ⟨⟨.b, 0, fun h ↦ by rcases h with h | h <;> cases h⟩, rfl, ?_, ?_⟩
    · intro x hx
      have hx' : x.fst = Ex25T.b := hx
      constructor
      · exact Ex25S.ext (by change Ex25T.b + x.fst = x.fst; rw [hx']; rfl) (zero_add x.snd)
      · exact Ex25S.ext (by change x.fst + Ex25T.b = x.fst; rw [hx']; rfl) (add_zero x.snd)
    · intro x hx
      have hx' : x.fst = Ex25T.b := hx
      refine ⟨⟨.b, -x.snd, fun h ↦ by rcases h with h | h <;> cases h⟩, rfl, ?_, ?_⟩
      · exact Ex25S.ext (by change x.fst + Ex25T.b = Ex25T.b; rw [hx']; rfl) (add_neg_cancel x.snd)
      · exact Ex25S.ext (by change Ex25T.b + x.fst = Ex25T.b; rw [hx']; rfl) (neg_add_cancel x.snd)

private lemma ex25S_partition :
    (∀ N ∈ ({ex25S₁, ex25S₂, ex25S₃} : Set (Set Ex25S)), IsSubNearRing N) ∧
    ({ex25S₁, ex25S₂, ex25S₃} : Set (Set Ex25S)).PairwiseDisjoint id ∧
    ⋃₀ ({ex25S₁, ex25S₂, ex25S₃} : Set (Set Ex25S)) = Set.univ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro N (rfl | rfl | rfl)
    · exact isSubNearRing_ex25S₁
    · exact isSubNearRing_ex25S₂
    · exact isSubNearRing_ex25S₃
  · intro N hN M hM hne
    change Disjoint N M
    rw [Set.disjoint_left]
    intro x hxN hxM
    rcases hN with rfl | rfl | rfl <;> rcases hM with rfl | rfl | rfl <;>
      first
      | exact hne rfl
      | (rcases hxN with h | h <;> simp [ex25S₂, ex25S₃, h] at hxM)
      | (rcases hxM with h | h <;> simp [ex25S₂, ex25S₃, h] at hxN)
      | (have ha : x.fst = .a := hxN; have hb : x.fst = .b := hxM; rw [ha] at hb; cases hb)
      | (have hb : x.fst = .b := hxN; have ha : x.fst = .a := hxM; rw [hb] at ha; cases ha)
  · ext x
    simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]
    cases h : x.fst
    · exact ⟨ex25S₁, Or.inl rfl, Or.inl h⟩
    · exact ⟨ex25S₂, Or.inr (Or.inl rfl), h⟩
    · exact ⟨ex25S₃, Or.inr (Or.inr rfl), h⟩
    · exact ⟨ex25S₁, Or.inl rfl, Or.inr h⟩

/-- **Example 2.5, part 1**:
$S = S_1 \cup S_2 \cup S_3 \subset T \times M_2(\mathbb{R})$ is a GLCR and multiplicatively
regular right-distributive seminearring. -/
theorem ex25_isGLCR_and_isMulRegular : IsGLCR Ex25S ∧ IsMulRegular Ex25S := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hsub, hdisj, hcov⟩ := ex25S_partition
    have hdecomp :
        ∃ ℱ : Set (Set Ex25S), (∀ N ∈ ℱ, IsSubNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
          ⋃₀ ℱ = Set.univ := ⟨{ex25S₁, ex25S₂, ex25S₃}, hsub, hdisj, hcov⟩
    exact ((@isGLCR_tfae Ex25S _ _ _).out 3 1).mp hdecomp
  · intro s
    cases h : s.fst
    · have hI : s.snd ∈ mat2RightIdeal := s.mem (Or.inl h)
      have hX : s.snd = mat2Top (s.snd 0 0) (s.snd 0 1) := eq_mat2Top_of_mem_rightIdeal hI
      by_cases ha : s.snd 0 0 ≠ 0
      · refine ⟨⟨.u, mat2Top (s.snd 0 0)⁻¹ 0, fun _ ↦ mat2Top_mem_rightIdeal _ _⟩, ?_⟩
        apply Ex25S.ext
        · rfl
        · change s.snd * mat2Top (s.snd 0 0)⁻¹ 0 * s.snd = s.snd
          rw [hX]
          exact mat2Top_mul_top_mul_top (s.snd 0 0) (s.snd 0 1) ha
      · push Not at ha
        by_cases hb : s.snd 0 1 ≠ 0
        · refine ⟨⟨.a, mat2BotLeft (s.snd 0 1)⁻¹, fun h ↦ by rcases h with h | h <;> cases h⟩, ?_⟩
          apply Ex25S.ext
          · rfl
          · change s.snd * mat2BotLeft (s.snd 0 1)⁻¹ * s.snd = s.snd
            rw [hX]
            exact mat2Top_mul_botLeft_mul_top (s.snd 0 0) (s.snd 0 1) hb
        · push Not at hb
          refine ⟨s, ?_⟩
          apply Ex25S.ext
          · rfl
          · have hzero : s.snd = 0 := by
              rw [hX, ha, hb]
              ext i j; fin_cases i <;> fin_cases j <;> rfl
            change s.snd * s.snd * s.snd = s.snd
            rw [hzero]
            simp
    · obtain ⟨B, hB⟩ := matrix2_isRegular s.snd
      refine ⟨⟨.a, B, fun h ↦ by rcases h with h | h <;> cases h⟩, ?_⟩
      exact Ex25S.ext rfl hB
    · obtain ⟨B, hB⟩ := matrix2_isRegular s.snd
      refine ⟨⟨.b, B, fun h ↦ by rcases h with h | h <;> cases h⟩, ?_⟩
      exact Ex25S.ext rfl hB
    · have hI : s.snd ∈ mat2RightIdeal := s.mem (Or.inr h)
      have hX : s.snd = mat2Top (s.snd 0 0) (s.snd 0 1) := eq_mat2Top_of_mem_rightIdeal hI
      by_cases ha : s.snd 0 0 ≠ 0
      · refine ⟨⟨.c, mat2Top (s.snd 0 0)⁻¹ 0, fun _ ↦ mat2Top_mem_rightIdeal _ _⟩, ?_⟩
        apply Ex25S.ext
        · rfl
        · change s.snd * mat2Top (s.snd 0 0)⁻¹ 0 * s.snd = s.snd
          rw [hX]
          exact mat2Top_mul_top_mul_top (s.snd 0 0) (s.snd 0 1) ha
      · push Not at ha
        by_cases hb : s.snd 0 1 ≠ 0
        · refine ⟨⟨.a, mat2BotLeft (s.snd 0 1)⁻¹, fun h ↦ by rcases h with h | h <;> cases h⟩, ?_⟩
          apply Ex25S.ext
          · rfl
          · change s.snd * mat2BotLeft (s.snd 0 1)⁻¹ * s.snd = s.snd
            rw [hX]
            exact mat2Top_mul_botLeft_mul_top (s.snd 0 0) (s.snd 0 1) hb
        · push Not at hb
          refine ⟨s, ?_⟩
          apply Ex25S.ext
          · rfl
          · have hzero : s.snd = 0 := by
              rw [hX, ha, hb]
              ext i j; fin_cases i <;> fin_cases j <;> rfl
            change s.snd * s.snd * s.snd = s.snd
            rw [hzero]
            simp

/-- The component sub-near-ring $S_1 = \{u, c\} \times I$ coincides with the
$\mathcal{H}^+$-class of $(u, 0)$ in $S$ (by Remark 2.7). -/
lemma ex25S₁_eq_greensHClass :
    ex25S₁ = greensHClass (⟨.u, 0, fun _ ↦ by exact ⟨rfl, rfl⟩⟩ : Ex25S) := by
  obtain ⟨hsub, hdisj, hcov⟩ := ex25S_partition
  exact subNearRing_eq_greensHClass_of_pairwiseDisjoint hsub hdisj hcov
    (N := ex25S₁) (Or.inl rfl) (Or.inl rfl)

/-- **Example 2.5, part 2**:
The component $\mathcal{H}^+$-class $S_1 = \{u, c\} \times I$ is not a regular near-ring,
witnessed by $s_1 = \left(u, \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}\right) \in S_1$. -/
theorem ex25_not_isRegularNearRing_S₁ : ¬ IsRegularNearRing ex25S₁ := by
  rintro ⟨_, hreg⟩
  let s₁ : Ex25S := ⟨.u, mat2Top 0 1, fun _ ↦ mat2Top_mem_rightIdeal 0 1⟩
  obtain ⟨t, htS₁, hsts⟩ := hreg s₁ (Or.inl rfl)
  have htI : t.snd ∈ mat2RightIdeal := t.mem htS₁
  have hprod : (s₁ * t * s₁).snd = 0 := mat2Top_nilpotent_square t.snd htI
  have heq : (s₁ * t * s₁).snd = s₁.snd := congrArg Ex25S.snd hsts
  rw [hprod] at heq
  have h01 := congrFun (congrFun heq 0) 1
  simp [s₁, mat2Top] at h01

/-- Not every $\mathcal{H}^+$-class of $S$ in Example 2.5 is a regular near-ring. -/
theorem ex25_not_forall_isRegularNearRing_greensHClass :
    ¬ ∀ x : Ex25S, IsRegularNearRing (greensHClass x) := by
  intro h
  exact ex25_not_isRegularNearRing_S₁
    (ex25S₁_eq_greensHClass ▸ h (⟨.u, 0, fun _ ↦ by exact ⟨rfl, rfl⟩⟩ : Ex25S))

/-- In Example 2.5, $S$ cannot be decomposed as a disjoint union of regular near-rings. -/
theorem ex25_not_exists_disjoint_regularNearRing :
    ¬ ∃ ℱ : Set (Set Ex25S), (∀ N ∈ ℱ, IsRegularNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
      ⋃₀ ℱ = Set.univ :=
  fun h ↦ ex25_not_forall_isRegularNearRing_greensHClass
    (((@theorem_mult_reg_tfae Ex25S _ _ _).out 3 2).mp h)

end Example25

section Example26

/-- The two-element semilattice $L = \{\alpha, \beta\}$ with left-zero multiplication
($x * y = x$) of Example 2.6. -/
inductive Ex26L
  | alpha
  | beta
  deriving DecidableEq

/-- Semilattice addition on $L = \{\alpha, \beta\}$ in Example 2.6. -/
def Ex26L.add : Ex26L → Ex26L → Ex26L
  | .alpha, .alpha => .alpha
  | _, _ => .beta

instance : Add Ex26L where
  add := Ex26L.add

instance : Mul Ex26L where
  mul x _ := x

instance : AddSemigroup Ex26L where
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

instance : AddCommSemigroup Ex26L where
  add_comm x y := by cases x <;> cases y <;> rfl

instance : Semigroup Ex26L where
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

instance : LeftDistribClass Ex26L where
  left_distrib x y z := by cases x <;> cases y <;> cases z <;> rfl

instance : RightDistribClass Ex26L where
  right_distrib x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- The two-element semiring $L = \{\alpha, \beta\}$ of Example 2.6 is multiplicatively
regular. -/
theorem ex26L_isMulRegular : IsMulRegular Ex26L :=
  fun x ↦ ⟨x, by cases x <;> rfl⟩

/-- Carrier type of the seminearring $S = T_1 \cup T_2 \subset L \times M_2(\mathbb{R})$
in Example 2.6, where $T_1 = \{\alpha\} \times I$ and $T_2 = \{\beta\} \times M_2(\mathbb{R})$. -/
@[ext]
structure Ex26S where
  /-- First coordinate in $L = \{\alpha, \beta\}$. -/
  fst : Ex26L
  /-- Second coordinate in $M_2(\mathbb{R})$. -/
  snd : Matrix (Fin 2) (Fin 2) ℝ
  /-- Membership condition ensuring $T_1 = \{\alpha\} \times I$. -/
  mem : fst = .alpha → snd ∈ mat2RightIdeal

instance : Add Ex26S where
  add x y :=
    { fst := x.fst + y.fst
      snd := x.snd + y.snd
      mem := fun hα ↦ by
        have hx : x.fst = .alpha := by
          cases hx' : x.fst <;> simp_all [HAdd.hAdd, Add.add, Ex26L.add]
        have hy : y.fst = .alpha := by
          cases hy' : y.fst <;> simp_all [HAdd.hAdd, Add.add, Ex26L.add]
        exact mat2RightIdeal_add_mem (x.mem hx) (y.mem hy) }

instance : Mul Ex26S where
  mul x y :=
    { fst := x.fst * y.fst
      snd := x.snd * y.snd
      mem := fun hα ↦ mat2RightIdeal_mul_right (x.mem hα) y.snd }

instance : AddSemigroup Ex26S where
  add_assoc x y z :=
    Ex26S.ext (add_assoc x.fst y.fst z.fst) (add_assoc x.snd y.snd z.snd)

instance : AddCommSemigroup Ex26S where
  add_comm x y :=
    Ex26S.ext (add_comm x.fst y.fst) (add_comm x.snd y.snd)

instance : Semigroup Ex26S where
  mul_assoc x y z :=
    Ex26S.ext (mul_assoc x.fst y.fst z.fst) (mul_assoc x.snd y.snd z.snd)

instance : LeftDistribClass Ex26S where
  left_distrib x y z :=
    Ex26S.ext (left_distrib x.fst y.fst z.fst) (left_distrib x.snd y.snd z.snd)

instance : RightDistribClass Ex26S where
  right_distrib x y z :=
    Ex26S.ext (right_distrib x.fst y.fst z.fst) (right_distrib x.snd y.snd z.snd)

/-- Component $T_1 = \{\alpha\} \times I \subset S$. -/
def ex26T₁ : Set Ex26S := {p | p.fst = .alpha}

/-- Component $T_2 = \{\beta\} \times M_2(\mathbb{R}) \subset S$. -/
def ex26T₂ : Set Ex26S := {p | p.fst = .beta}

lemma isZeroSymmetricNearRing_ex26T₁ : IsZeroSymmetricNearRing ex26T₁ := by
  have hnr : IsSubNearRing ex26T₁ :=
    { nonempty := ⟨⟨.alpha, 0, fun _ ↦ ⟨rfl, rfl⟩⟩, rfl⟩
      add_mem := fun {x y} hx hy ↦ by
        change (x + y).fst = Ex26L.alpha
        have hx' : x.fst = Ex26L.alpha := hx
        have hy' : y.fst = Ex26L.alpha := hy
        simp [HAdd.hAdd, Add.add, Ex26L.add, hx', hy']
      mul_mem := fun hx _ ↦ hx
      exists_zero := ⟨⟨.alpha, 0, fun _ ↦ ⟨rfl, rfl⟩⟩, rfl,
        fun x hx ↦ by
          have hx' : x.fst = Ex26L.alpha := hx
          constructor
          · exact Ex26S.ext (by simp [HAdd.hAdd, Add.add, Ex26L.add, hx']) (zero_add x.snd)
          · exact Ex26S.ext (by simp [HAdd.hAdd, Add.add, Ex26L.add, hx']) (add_zero x.snd),
        fun x hx ↦ by
          have hx' : x.fst = Ex26L.alpha := hx
          refine ⟨⟨.alpha, -x.snd, fun _ ↦ mat2RightIdeal_neg_mem (x.mem hx)⟩, rfl, ?_, ?_⟩
          · exact Ex26S.ext (by simp [HAdd.hAdd, Add.add, Ex26L.add, hx']) (add_neg_cancel x.snd)
          · exact Ex26S.ext (by simp [HAdd.hAdd, Add.add, Ex26L.add, hx']) (neg_add_cancel x.snd)⟩ }
  refine ⟨hnr, fun e heT heid a haT ↦ ?_⟩
  have he_self : e + e = e := (heid e heT).1
  have he_mat : e.snd + e.snd = e.snd := congrArg Ex26S.snd he_self
  have he_zero : e.snd = 0 := by
    simpa [add_sub_cancel_right, sub_self] using congrArg (· - e.snd) he_mat
  apply Ex26S.ext
  · exact haT.trans heT.symm
  · change a.snd * e.snd = e.snd
    rw [he_zero]
    exact mul_zero a.snd

lemma isZeroSymmetricNearRing_ex26T₂ : IsZeroSymmetricNearRing ex26T₂ := by
  have hnr : IsSubNearRing ex26T₂ :=
    { nonempty := ⟨⟨.beta, 0, fun h ↦ by cases h⟩, rfl⟩
      add_mem := fun {x _} hx _ ↦ by
        change (x + _).fst = Ex26L.beta
        have hx' : x.fst = Ex26L.beta := hx
        simp [HAdd.hAdd, Add.add, Ex26L.add, hx']
      mul_mem := fun hx _ ↦ hx
      exists_zero := ⟨⟨.beta, 0, fun h ↦ by cases h⟩, rfl,
        fun x hx ↦ by
          have hx' : x.fst = Ex26L.beta := hx
          constructor
          · exact Ex26S.ext (by change Ex26L.beta + x.fst = x.fst; rw [hx']; rfl) (zero_add x.snd)
          · exact Ex26S.ext (by change x.fst + Ex26L.beta = x.fst; rw [hx']; rfl) (add_zero x.snd),
        fun x hx ↦ by
          have hx' : x.fst = Ex26L.beta := hx
          refine ⟨⟨.beta, -x.snd, fun h ↦ by cases h⟩, rfl, ?_, ?_⟩
          · exact Ex26S.ext (by change x.fst + Ex26L.beta = Ex26L.beta; rw [hx']; rfl)
              (add_neg_cancel x.snd)
          · exact Ex26S.ext (by change Ex26L.beta + x.fst = Ex26L.beta; rw [hx']; rfl)
              (neg_add_cancel x.snd)⟩ }
  refine ⟨hnr, fun e heT heid a haT ↦ ?_⟩
  have he_self : e + e = e := (heid e heT).1
  have he_mat : e.snd + e.snd = e.snd := congrArg Ex26S.snd he_self
  have he_zero : e.snd = 0 := by
    simpa [add_sub_cancel_right, sub_self] using congrArg (· - e.snd) he_mat
  apply Ex26S.ext
  · exact haT.trans heT.symm
  · change a.snd * e.snd = e.snd
    rw [he_zero]
    exact mul_zero a.snd

private lemma ex26S_partition :
    (∀ N ∈ ({ex26T₁, ex26T₂} : Set (Set Ex26S)), IsZeroSymmetricNearRing N) ∧
    ({ex26T₁, ex26T₂} : Set (Set Ex26S)).PairwiseDisjoint id ∧
    ⋃₀ ({ex26T₁, ex26T₂} : Set (Set Ex26S)) = Set.univ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro N (rfl | rfl)
    · exact isZeroSymmetricNearRing_ex26T₁
    · exact isZeroSymmetricNearRing_ex26T₂
  · intro N hN M hM hne
    change Disjoint N M
    rw [Set.disjoint_left]
    intro x hxN hxM
    rcases hN with rfl | rfl <;> rcases hM with rfl | rfl
    · exact hne rfl
    · have ha : x.fst = .alpha := hxN
      have hb : x.fst = .beta := hxM
      rw [ha] at hb
      cases hb
    · have hb : x.fst = .beta := hxN
      have ha : x.fst = .alpha := hxM
      rw [hb] at ha
      cases ha
    · exact hne rfl
  · ext x
    simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]
    cases h : x.fst
    · exact ⟨ex26T₁, Or.inl rfl, h⟩
    · exact ⟨ex26T₂, Or.inr rfl, h⟩

/-- **Example 2.6, part 1**:
$S = T_1 \cup T_2 \subset L \times M_2(\mathbb{R})$ is both GLCR and GRCR, as well as
multiplicatively regular. -/
theorem ex26_isGLCR_isGRCR_and_isMulRegular :
    (IsGLCR Ex26S ∧ IsGRCR Ex26S) ∧ IsMulRegular Ex26S := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hzs, hdisj, hcov⟩ := ex26S_partition
    have hdecomp :
        ∃ ℱ : Set (Set Ex26S), (∀ N ∈ ℱ, IsZeroSymmetricNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
          ⋃₀ ℱ = Set.univ := ⟨{ex26T₁, ex26T₂}, hzs, hdisj, hcov⟩
    exact ((@isGLCR_and_isGRCR_tfae Ex26S _ _ _).out 3 1).mp hdecomp
  · intro s
    cases h : s.fst
    · have hI : s.snd ∈ mat2RightIdeal := s.mem h
      have hX : s.snd = mat2Top (s.snd 0 0) (s.snd 0 1) := eq_mat2Top_of_mem_rightIdeal hI
      by_cases ha : s.snd 0 0 ≠ 0
      · refine ⟨⟨.alpha, mat2Top (s.snd 0 0)⁻¹ 0, fun _ ↦ mat2Top_mem_rightIdeal _ _⟩, ?_⟩
        apply Ex26S.ext
        · rfl
        · change s.snd * mat2Top (s.snd 0 0)⁻¹ 0 * s.snd = s.snd
          rw [hX]
          exact mat2Top_mul_top_mul_top (s.snd 0 0) (s.snd 0 1) ha
      · push Not at ha
        by_cases hb : s.snd 0 1 ≠ 0
        · refine ⟨⟨.beta, mat2BotLeft (s.snd 0 1)⁻¹, fun h ↦ by cases h⟩, ?_⟩
          apply Ex26S.ext
          · rfl
          · change s.snd * mat2BotLeft (s.snd 0 1)⁻¹ * s.snd = s.snd
            rw [hX]
            exact mat2Top_mul_botLeft_mul_top (s.snd 0 0) (s.snd 0 1) hb
        · push Not at hb
          refine ⟨s, ?_⟩
          apply Ex26S.ext
          · rfl
          · have hzero : s.snd = 0 := by
              rw [hX, ha, hb]
              ext i j; fin_cases i <;> fin_cases j <;> rfl
            change s.snd * s.snd * s.snd = s.snd
            rw [hzero]
            simp
    · obtain ⟨B, hB⟩ := matrix2_isRegular s.snd
      refine ⟨⟨.beta, B, fun h ↦ by cases h⟩, ?_⟩
      exact Ex26S.ext rfl hB

/-- The component skew-ring $T_1 = \{\alpha\} \times I$ coincides with the
$\mathcal{H}^+$-class of $(\alpha, 0)$ in $S$ (by Remark 2.7). -/
lemma ex26T₁_eq_greensHClass :
    ex26T₁ = greensHClass (⟨.alpha, 0, fun _ ↦ by exact ⟨rfl, rfl⟩⟩ : Ex26S) := by
  obtain ⟨hzs, hdisj, hcov⟩ := ex26S_partition
  exact subNearRing_eq_greensHClass_of_pairwiseDisjoint
    (fun N hN ↦ (hzs N hN).1) hdisj hcov (N := ex26T₁) (Or.inl rfl) rfl

/-- **Example 2.6, part 2**:
The component $\mathcal{H}^+$-class $T_1 = \{\alpha\} \times I$ is not a regular near-ring,
witnessed by $s_1 = \left(\alpha, \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}\right) \in T_1$. -/
theorem ex26_not_isRegularNearRing_T₁ : ¬ IsRegularNearRing ex26T₁ := by
  rintro ⟨_, hreg⟩
  let s₁ : Ex26S := ⟨.alpha, mat2Top 0 1, fun _ ↦ mat2Top_mem_rightIdeal 0 1⟩
  obtain ⟨t, htT₁, hsts⟩ := hreg s₁ rfl
  have htI : t.snd ∈ mat2RightIdeal := t.mem htT₁
  have hprod : (s₁ * t * s₁).snd = 0 := mat2Top_nilpotent_square t.snd htI
  have heq : (s₁ * t * s₁).snd = s₁.snd := congrArg Ex26S.snd hsts
  rw [hprod] at heq
  have h01 := congrFun (congrFun heq 0) 1
  simp [s₁, mat2Top] at h01

/-- Not every $\mathcal{H}^+$-class of $S$ in Example 2.6 is a regular near-ring. -/
theorem ex26_not_forall_isRegularNearRing_greensHClass :
    ¬ ∀ x : Ex26S, IsRegularNearRing (greensHClass x) := by
  intro h
  exact ex26_not_isRegularNearRing_T₁
    (ex26T₁_eq_greensHClass ▸ h (⟨.alpha, 0, fun _ ↦ by exact ⟨rfl, rfl⟩⟩ : Ex26S))

/-- In Example 2.6, $S$ cannot be decomposed as a disjoint union of regular near-rings. -/
theorem ex26_not_exists_disjoint_regularNearRing :
    ¬ ∃ ℱ : Set (Set Ex26S), (∀ N ∈ ℱ, IsRegularNearRing N) ∧ ℱ.PairwiseDisjoint id ∧
      ⋃₀ ℱ = Set.univ :=
  fun h ↦ ex26_not_forall_isRegularNearRing_greensHClass
    (((@theorem_mult_reg_tfae Ex26S _ _ _).out 3 2).mp h)

end Example26

end Papers.arxiv_2507_06572
