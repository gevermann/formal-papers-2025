module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Nils van de Berg, Robin
   Simoens, "Counting cospectral graphs obtained via switching", arXiv:2503.08627,
   https://arxiv.org/abs/2503.08627, DOI: https://doi.org/10.1016/j.disc.2025.114775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08627.Defs
import Mathlib.Tactic.FinCases

/-!
# Sporadic `Q`-Switching Methods (`AH_6` and Fano)

Formalizes the two sporadic `Q`-switching methods in Section 2.2 (`sec:switching`, lines 206–362)
of Abiad, van de Berg, and Simoens, *Counting cospectral graphs obtained via switching*
(`arXiv:2503.08627`):
1. `qAH6`, `ah6Graph`, `ah6SwitchedGraph`, `IsAH6SwitchingTriple`, and `ah6Switch` (Theorem 7,
   `thm:ahswitching`, lines 206–255, 337–348).
2. `qFano`, `fanoLine`, `fanoOval`, `fanoGraphA`, `fanoGraphB`, `fanoGraphBSwitched`,
   `IsFanoSwitchingSet`, and `fanoSwitch` (Theorem 8, `thm:fano`, lines 259–359).

## Main declarations

- `Papers.«arxiv-2503.08627».qAH6Rat`, `Papers.«arxiv-2503.08627».qAH6`,
  `Papers.«arxiv-2503.08627».ah6Graph`, `Papers.«arxiv-2503.08627».ah6SwitchedGraph`,
  `Papers.«arxiv-2503.08627».ah6ShiftPerm`, `Papers.«arxiv-2503.08627».IsAH6SwitchingTriple`,
  `Papers.«arxiv-2503.08627».ah6Switch`, `Papers.«arxiv-2503.08627».ah6Switch_eq_qSwitch`,
  `Papers.«arxiv-2503.08627».qFanoRat`, `Papers.«arxiv-2503.08627».qFano`,
  `Papers.«arxiv-2503.08627».fanoShift`, `Papers.«arxiv-2503.08627».fanoLine`,
  `Papers.«arxiv-2503.08627».fanoOval`, `Papers.«arxiv-2503.08627».fanoGraphA`,
  `Papers.«arxiv-2503.08627».fanoGraphB`, `Papers.«arxiv-2503.08627».fanoGraphBSwitched`,
  `Papers.«arxiv-2503.08627».IsFanoSwitchingSet`, `Papers.«arxiv-2503.08627».fanoSwitch`,
  `Papers.«arxiv-2503.08627».fanoSwitch_eq_qSwitch`

## Formalization notes

None in Section 2.2.
-/

public section

namespace Papers.arxiv_2503_08627

open scoped Matrix

/-! ### Private Half-Integral Switching Helpers -/

private lemma not_intCast_of_mul_eq {d a : ℤ} {x : ℝ} (hd : (d : ℝ) * x = a)
    (hnd : ¬ d ∣ a) : ¬ ∃ z : ℤ, x = (z : ℝ) := fun ⟨z, hz⟩ ↦
  hnd ⟨z, (Int.cast_injective (by push_cast; rw [← hz]; exact hd : ((d * z : ℤ) : ℝ) = a)).symm⟩
private lemma map_adjMatrix_ratCast {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℚ).map (Rat.castHom ℝ) = G.adjMatrix ℝ := by
  ext i j; simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
private lemma map_mul_ratCast {V : Type*} [Fintype V] (A B : Matrix V V ℚ) :
    (A * B).map (Rat.castHom ℝ) = A.map (Rat.castHom ℝ) * B.map (Rat.castHom ℝ) := by
  ext i j; simp [Matrix.mul_apply]
private lemma map_mul_intCast {V : Type*} [Fintype V] (A B : Matrix V V ℤ) :
    (A * B).map (Int.castRingHom ℚ) =
      A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) := by
  ext i j; simp [Matrix.mul_apply]
private lemma isRegularOrthogonal_of_rat {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℚ} (hO : Q * Qᵀ = 1) (hrow : ∀ i : V, ∑ j : V, Q i j = 1) :
    (Q.map (Rat.castHom ℝ)).IsRegularOrthogonal := by
  refine ⟨(Matrix.mem_orthogonalGroup_iff V ℝ).mpr ?_, 1, fun i ↦ by
    simpa [Matrix.map_apply] using congrArg (Rat.cast (K := ℝ)) (hrow i)⟩
  rw [show (Q.map (Rat.castHom ℝ))ᵀ = Qᵀ.map (Rat.castHom ℝ) by ext i j; simp,
    ← map_mul_ratCast, hO]; ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
private lemma switchedAdjMatrix_eq_of_rat {V : Type*} [Fintype V] (Q : Matrix V V ℚ)
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : Qᵀ * G₁.adjMatrix ℚ * Q = G₂.adjMatrix ℚ) :
    Matrix.switchedAdjMatrix (Q.map (Rat.castHom ℝ)) G₁ = G₂.adjMatrix ℝ := by
  rw [Matrix.switchedAdjMatrix_def,
    show (Q.map (Rat.castHom ℝ))ᵀ = Qᵀ.map (Rat.castHom ℝ) by ext i j; simp,
    ← map_adjMatrix_ratCast G₁, ← map_mul_ratCast, ← map_mul_ratCast, h, map_adjMatrix_ratCast]
private lemma mulVec_rat_bool_apply {V : Type*} [Fintype V]
    (Q : Matrix V V ℚ) {v : V → ℝ} (hv : Matrix.IsBinaryVec v) (i : V) :
    ((Q.map (Rat.castHom ℝ))ᵀ *ᵥ v) i =
      ((Qᵀ *ᵥ fun k ↦ if Matrix.binaryVecEquivBool ⟨v, hv⟩ k then (1 : ℚ) else 0) i : ℝ) := by
  classical
  have hvec : (fun k ↦ if Matrix.binaryVecEquivBool ⟨v, hv⟩ k then (1 : ℝ) else 0) = v :=
    congrArg Subtype.val (Matrix.binaryVecEquivBool.symm_apply_apply ⟨v, hv⟩)
  conv_lhs => rw [← hvec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]; push_cast
  exact Finset.sum_congr rfl fun k _ ↦ by cases Matrix.binaryVecEquivBool ⟨v, hv⟩ k <;> simp
private lemma isRespectingVec_rat_iff {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℚ) {v : V → ℝ} :
    Matrix.IsRespectingVec (Q.map (Rat.castHom ℝ)) v ↔
      ∃ hv : Matrix.IsBinaryVec v,
        Matrix.binaryVecEquivBool ⟨v, hv⟩ ∈ Q.ratRespectingBools := by
  refine ⟨fun ⟨hv, hQv⟩ ↦ ⟨hv, (Matrix.mem_ratRespectingBools Q _).mpr fun j ↦ ?_⟩,
    fun ⟨hv, hb⟩ ↦ ⟨hv, fun j ↦ ?_⟩⟩
  · rcases (mulVec_rat_bool_apply Q hv j ▸ hQv j) with h0 | h1 <;>
      [exact Or.inl (Rat.cast_injective (α := ℝ) (by simpa only [Rat.cast_zero] using h0));
       exact Or.inr (Rat.cast_injective (α := ℝ) (by simpa only [Rat.cast_one] using h1))]
  · rw [mulVec_rat_bool_apply Q hv j]
    rcases (Matrix.mem_ratRespectingBools Q _).mp hb j with h0 | h1 <;>
      [exact Or.inl (by rw [h0, Rat.cast_zero]); exact Or.inr (by rw [h1, Rat.cast_one])]
private lemma areRCospectral_of_eq_qSwitch {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {Q : Matrix V V ℝ} (hQ : Q.IsRegularOrthogonal) {X : V ↪ W}
    (hGX : G.HasQSwitchingTuple Q X) (heq : H = G.qSwitch Q X) : G.AreRCospectral H := by
  classical
  have hrc := SimpleGraph.areRCospectral_qSwitch hQ hGX; subst heq
  cases Subsingleton.elim (inferInstance : DecidableRel (G.qSwitch Q X).Adj)
    (Classical.decRel (G.qSwitch Q X).Adj); exact hrc
private lemma eq_qSwitch_of_cases {V W : Type*} [Fintype W] [DecidableEq W]
    {G H : SimpleGraph W} [DecidableRel G.Adj] {Q : Matrix V V ℝ} {X : V ↪ W}
    (h1 : ∀ i j : V, H.Adj (X i) (X j) ↔ (G.qSwitch Q X).Adj (X i) (X j))
    (h2 : ∀ i : V, ∀ w ∉ Set.range X, H.Adj (X i) w ↔ (G.qSwitch Q X).Adj (X i) w)
    (h3 : ∀ u ∉ Set.range X, ∀ v ∉ Set.range X, H.Adj u v ↔ (G.qSwitch Q X).Adj u v) :
    H = G.qSwitch Q X := by
  ext u v; by_cases hu : u ∈ Set.range X <;> by_cases hv : v ∈ Set.range X
  · obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv; exact h1 i j
  · obtain ⟨i, rfl⟩ := hu; exact h2 i v hv
  · obtain ⟨j, rfl⟩ := hv; rw [H.adj_comm, (G.qSwitch Q X).adj_comm]; exact h2 j u hu
  · exact h3 u hu v hv
private def edgesAdjInt {n : ℕ} (es : List (Fin n × Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if i ≠ j ∧ ((i, j) ∈ es ∨ (j, i) ∈ es) then 1 else 0
private lemma adjMatrix_rat_eq_edgesAdjInt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (es : List (Fin n × Fin n)) (h : ∀ u v, G.Adj u v ↔ u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)) :
    G.adjMatrix ℚ = (edgesAdjInt es).map (Int.castRingHom ℚ) := by
  ext i j; simp only [SimpleGraph.adjMatrix_apply, Matrix.map_apply, edgesAdjInt, Matrix.of_apply,
    h, eq_intCast]; split_ifs <;> simp
private lemma isRegularOrthogonal_halfInt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    {QInt : Matrix (Fin n) (Fin n) ℤ} (hQ : Q = (1 / 2 : ℚ) • QInt.map (Int.castRingHom ℚ))
    (hO : QInt * QIntᵀ = (4 : ℤ) • 1) (hr : ∀ i : Fin n, ∑ j : Fin n, QInt i j = 2) :
    (Q.map (Rat.castHom ℝ)).IsRegularOrthogonal := by
  refine isRegularOrthogonal_of_rat ?_ fun i ↦ by
    rw [hQ]; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, eq_intCast,
      ← Finset.mul_sum, show (∑ j : Fin n, (QInt i j : ℚ)) = 2 by exact_mod_cast hr i]; norm_num
  rw [hQ, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show (QInt.map (Int.castRingHom ℚ))ᵀ = QIntᵀ.map (Int.castRingHom ℚ) by ext i j; rfl,
    ← map_mul_intCast, hO]
  ext i j; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, eq_intCast,
    Matrix.one_apply]; by_cases hij : i = j <;> [(simp [hij]; norm_num); simp [hij]]
private lemma hasNoIntegralCols_halfInt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    {QInt : Matrix (Fin n) (Fin n) ℤ} (hQ : Q = (1 / 2 : ℚ) • QInt.map (Int.castRingHom ℚ))
    (h1 : ∀ c : Fin n, ∃ r : Fin n, QInt r c = 1) :
    (Q.map (Rat.castHom ℝ)).HasNoIntegralCols := fun j hj ↦ by
  obtain ⟨r, hr⟩ := h1 j; have hrq : Q r j = 1 / 2 := by rw [hQ]; simp [hr]
  exact not_intCast_of_mul_eq (d := 2) (a := 1)
    (by simpa [Matrix.map_apply] using (by rw [hrq]; norm_num : (2 : ℝ) * (Q r j : ℝ) = 1))
    (by decide) (hj r)
private lemma switchedAdjMatrix_halfInt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    {QInt : Matrix (Fin n) (Fin n) ℤ} (hQ : Q = (1 / 2 : ℚ) • QInt.map (Int.castRingHom ℚ))
    {G₁ G₂ : SimpleGraph (Fin n)} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {es₁ es₂ : List (Fin n × Fin n)}
    (h₁ : ∀ u v, G₁.Adj u v ↔ u ≠ v ∧ ((u, v) ∈ es₁ ∨ (v, u) ∈ es₁))
    (h₂ : ∀ u v, G₂.Adj u v ↔ u ≠ v ∧ ((u, v) ∈ es₂ ∨ (v, u) ∈ es₂))
    (hconj : QIntᵀ * edgesAdjInt es₁ * QInt = (4 : ℤ) • edgesAdjInt es₂) :
    Matrix.switchedAdjMatrix (Q.map (Rat.castHom ℝ)) G₁ = G₂.adjMatrix ℝ := by
  refine switchedAdjMatrix_eq_of_rat Q G₁ G₂ ?_
  rw [hQ, adjMatrix_rat_eq_edgesAdjInt G₁ es₁ h₁, adjMatrix_rat_eq_edgesAdjInt G₂ es₂ h₂,
    Matrix.transpose_smul]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show (QInt.map (Int.castRingHom ℚ))ᵀ = QIntᵀ.map (Int.castRingHom ℚ) by ext i j; rfl,
    ← map_mul_intCast, ← map_mul_intCast, hconj]
  ext i j; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, eq_intCast, Int.cast_mul,
    Int.cast_ofNat]; ring
private lemma halfInt_transpose_mulVec_apply {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    {QInt : Matrix (Fin n) (Fin n) ℤ} (hQ : Q = (1 / 2 : ℚ) • QInt.map (Int.castRingHom ℚ))
    (b : Fin n → Bool) (j : Fin n) :
    (Qᵀ *ᵥ fun k ↦ if b k then (1 : ℚ) else 0) j =
      (1 / 2 : ℚ) * ((QIntᵀ *ᵥ fun k ↦ if b k then (1 : ℤ) else 0) j : ℚ) := by
  rw [hQ]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, eq_intCast]
  push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by cases b k <;> simp [mul_comm]
private lemma half_rat_eq_zero_iff (z : ℤ) : (1 / 2 : ℚ) * (z : ℚ) = 0 ↔ z = 0 :=
  ⟨fun h ↦ by exact_mod_cast (by linarith : (z : ℚ) = 0), fun h ↦ by simp [h]⟩
private lemma half_rat_eq_one_iff (z : ℤ) : (1 / 2 : ℚ) * (z : ℚ) = 1 ↔ z = 2 :=
  ⟨fun h ↦ by exact_mod_cast (by linarith : (z : ℚ) = 2), fun h ↦ by rw [h]; norm_num⟩
private lemma halfInt_mem_ratRespectingBools_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
    {QInt : Matrix (Fin n) (Fin n) ℤ} (hQ : Q = (1 / 2 : ℚ) • QInt.map (Int.castRingHom ℚ))
    (b : Fin n → Bool) :
    b ∈ Q.ratRespectingBools ↔ ∀ j : Fin n,
      (QIntᵀ *ᵥ fun k ↦ if b k then (1 : ℤ) else 0) j = 0 ∨
      (QIntᵀ *ᵥ fun k ↦ if b k then (1 : ℤ) else 0) j = 2 := by
  rw [Matrix.mem_ratRespectingBools]; exact forall_congr' fun j ↦ by
    simp only [halfInt_transpose_mulVec_apply hQ, half_rat_eq_zero_iff, half_rat_eq_one_iff]
private lemma rat_cast_eq_one_iff (q : ℚ) : (q : ℝ) = 1 ↔ q = 1 := by
  rw [← Rat.cast_one (α := ℝ), Rat.cast_inj]
private lemma isBinaryVec_adj {n : ℕ} {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (X : Fin n ↪ W) (w : W) :
    Matrix.IsBinaryVec (fun k : Fin n ↦ if G.Adj (X k) w then (1 : ℝ) else 0) :=
  fun k ↦ by dsimp only; split_ifs <;> simp
private lemma isSwitchingGraph_comap_of_mem {n : ℕ} {W : Type*} {G : SimpleGraph W}
    [DecidableRel G.Adj] {Q : Matrix (Fin n) (Fin n) ℝ} {Γ : SimpleGraph (Fin n)}
    {X : Fin n ↪ W} (hcom : G.comap X = Γ) (hmem : Γ ∈ switchingGraphs Q) :
    Matrix.IsSwitchingGraph Q (G.comap X) := by
  classical
  rw [Matrix.isSwitchingGraph_iff, Matrix.switchedAdjMatrix_def,
    show (G.comap X).adjMatrix ℝ = Γ.adjMatrix ℝ by
      ext a b; simp [SimpleGraph.adjMatrix_apply, hcom]]
  exact (mem_switchingGraphs_iff Q Γ).mp hmem
private lemma comap_qSwitch_adj_of_switchedAdjMatrix {n : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj] {Q : Matrix (Fin n) (Fin n) ℝ}
    {Γ₁ Γ₂ : SimpleGraph (Fin n)} [DecidableRel Γ₁.Adj] [DecidableRel Γ₂.Adj] {X : Fin n ↪ W}
    (hcom : G.comap X = Γ₁) (hsw : Matrix.switchedAdjMatrix Q Γ₁ = Γ₂.adjMatrix ℝ) (i j : Fin n) :
    (G.qSwitch Q X).Adj (X i) (X j) ↔ Γ₂.Adj i j := by
  change ((G.qSwitch Q X).comap X).Adj i j ↔ _
  rw [SimpleGraph.comap_qSwitch_adj_iff, show Matrix.switchedAdjMatrix Q (G.comap X) =
    Γ₂.adjMatrix ℝ by rw [Matrix.switchedAdjMatrix_def, show (G.comap X).adjMatrix ℝ =
      Γ₁.adjMatrix ℝ by ext a b; simp [SimpleGraph.adjMatrix_apply, hcom],
      ← Matrix.switchedAdjMatrix_def, hsw], SimpleGraph.adjMatrix_apply]
  by_cases had : Γ₂.Adj i j <;> simp [had, Γ₂.ne_of_adj]

/-! ### 1. `AH_6`-Switching Matrix and Theorem 7 (`thm:ahswitching`, lines 206–255, 337–348) -/

private def qAH6Int : Matrix (Fin 6) (Fin 6) ℤ :=
  !![ 1,  1,  0,  0,  1, -1; 1,  1,  0,  0, -1,  1;
      1, -1,  1,  1,  0,  0; -1,  1,  1,  1,  0,  0;
      0,  0,  1, -1,  1,  1; 0,  0, -1,  1,  1,  1]

/-- Rational `AH_6` regular orthogonal matrix of level `2` (`paper_enumeration.tex`,
lines 339–348). -/
def qAH6Rat : Matrix (Fin 6) (Fin 6) ℚ :=
  !![ 1/2,  1/2,    0,    0,  1/2, -1/2; 1/2,  1/2,    0,    0, -1/2,  1/2;
      1/2, -1/2,  1/2,  1/2,    0,    0; -1/2,  1/2,  1/2,  1/2,    0,    0;
        0,    0,  1/2, -1/2,  1/2,  1/2; 0,    0, -1/2,  1/2,  1/2,  1/2]

/-- Real `AH_6` regular orthogonal matrix. -/
noncomputable def qAH6 : Matrix (Fin 6) (Fin 6) ℝ := qAH6Rat.map (Rat.castHom ℝ)

theorem qAH6_def : qAH6 = qAH6Rat.map (Rat.castHom ℝ) := by rfl

private lemma qAH6Rat_eq : qAH6Rat = (1 / 2 : ℚ) • qAH6Int.map (Int.castRingHom ℚ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qAH6Rat, qAH6Int] <;> norm_num

/-- Entrywise half-integer representation of `qAH6Rat`. -/
theorem qAH6Rat_entry_eq (i j : Fin 6) :
    qAH6Rat i j =
      (1 / 2 : ℚ) *
        ((!![ 1,  1,  0,  0,  1, -1; 1,  1,  0,  0, -1,  1;
              1, -1,  1,  1,  0,  0; -1,  1,  1,  1,  0,  0;
              0,  0,  1, -1,  1,  1; 0,  0, -1,  1,  1,  1] :
            Matrix (Fin 6) (Fin 6) ℤ) i j : ℚ) := by
  fin_cases i <;> fin_cases j <;> simp [qAH6Rat] <;> norm_num

private lemma qAH6Int_mul_transpose : qAH6Int * qAH6Intᵀ = (4 : ℤ) • 1 := by decide
private lemma qAH6Int_rowSum : ∀ i : Fin 6, ∑ j : Fin 6, qAH6Int i j = 2 := by decide
private lemma qAH6Int_has_one : ∀ c : Fin 6, ∃ r : Fin 6, qAH6Int r c = 1 := by decide

theorem qAH6_isRegularOrthogonal : qAH6.IsRegularOrthogonal :=
  isRegularOrthogonal_halfInt qAH6Rat_eq qAH6Int_mul_transpose qAH6Int_rowSum

theorem qAH6_hasNoIntegralCols : qAH6.HasNoIntegralCols :=
  hasNoIntegralCols_halfInt qAH6Rat_eq qAH6Int_has_one

theorem qAH6_isQSwitchingMatrix : IsQSwitchingMatrix qAH6 :=
  (isQSwitchingMatrix_iff _).mpr
    ⟨qAH6_isRegularOrthogonal.mem_orthogonalGroup, qAH6_hasNoIntegralCols⟩

/-- 6-vertex graph `AH_6` before switching (lines 226–228). -/
def ah6Graph : SimpleGraph (Fin 6) :=
  graphOfEdges [(1, 3), (1, 2), (1, 5), (3, 4), (3, 5), (5, 0)]

theorem ah6Graph_adj (u v : Fin 6) :
    ah6Graph.Adj u v ↔
      u ≠ v ∧ ((u, v) ∈ [(1, 3), (1, 2), (1, 5), (3, 4), (3, 5), (5, 0)] ∨
        (v, u) ∈ [(1, 3), (1, 2), (1, 5), (3, 4), (3, 5), (5, 0)]) := graphOfEdges_adj _ u v

instance instDecidableRelAh6GraphAdj : DecidableRel ah6Graph.Adj :=
  fun u v ↦ decidable_of_iff _ (ah6Graph_adj u v).symm

/-- 6-vertex graph `AH_6` after switching (lines 250–252). -/
def ah6SwitchedGraph : SimpleGraph (Fin 6) :=
  graphOfEdges [(1, 3), (1, 4), (1, 5), (3, 0), (3, 5), (5, 2)]

theorem ah6SwitchedGraph_adj (u v : Fin 6) :
    ah6SwitchedGraph.Adj u v ↔
      u ≠ v ∧ ((u, v) ∈ [(1, 3), (1, 4), (1, 5), (3, 0), (3, 5), (5, 2)] ∨
        (v, u) ∈ [(1, 3), (1, 4), (1, 5), (3, 0), (3, 5), (5, 2)]) := graphOfEdges_adj _ u v

instance instDecidableRelAh6SwitchedGraphAdj : DecidableRel ah6SwitchedGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (ah6SwitchedGraph_adj u v).symm

private lemma qAH6Int_conj_ah6 :
    qAH6Intᵀ * edgesAdjInt [(1, 3), (1, 2), (1, 5), (3, 4), (3, 5), (5, 0)] * qAH6Int =
      (4 : ℤ) • edgesAdjInt [(1, 3), (1, 4), (1, 5), (3, 0), (3, 5), (5, 2)] := by decide

private lemma ah6_switchedAdjMatrix :
    Matrix.switchedAdjMatrix qAH6 ah6Graph = ah6SwitchedGraph.adjMatrix ℝ :=
  qAH6_def ▸
    switchedAdjMatrix_halfInt qAH6Rat_eq ah6Graph_adj ah6SwitchedGraph_adj qAH6Int_conj_ah6

theorem ah6Graph_mem_switchingGraphs_qAH6 : ah6Graph ∈ switchingGraphs qAH6 := by
  rw [mem_switchingGraphs_iff, Matrix.isSwitchingGraph_iff, ah6_switchedAdjMatrix]
  exact SimpleGraph.isAdjMatrix_adjMatrix ℝ ah6SwitchedGraph

theorem ah6Graph_compl_mem_switchingGraphs_qAH6 : ah6Graphᶜ ∈ switchingGraphs qAH6 :=
  (mem_switchingGraphs_iff _ _).mpr
    (((mem_switchingGraphs_iff _ _).mp ah6Graph_mem_switchingGraphs_qAH6).compl
      qAH6_isRegularOrthogonal)

/-- Cyclic pair-left-shift permutation on `Fin 6` (`C_2 ↦ C_1, C_3 ↦ C_2, C_1 ↦ C_3`). -/
def ah6ShiftPerm : Equiv.Perm (Fin 6) := Equiv.subRight (2 : Fin 6)

@[simp] theorem ah6ShiftPerm_apply (i : Fin 6) : ah6ShiftPerm i = i - 2 := by rfl
@[simp] theorem ah6ShiftPerm_symm_apply (i : Fin 6) : ah6ShiftPerm.symm i = i + 2 := by rfl

private def ah6PairDeg {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (X : Fin 6 ↪ W) (a b : Fin 6) (w : W) : ℕ :=
  (if G.Adj (X a) w then 1 else 0) + (if G.Adj (X b) w then 1 else 0)

/-- Combinatorial `AH_6`-switching triple condition (`\label{thm:ahswitching}`, lines 207–231). -/
def IsAH6SwitchingTriple {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (X : Fin 6 ↪ W) : Prop :=
  G.comap X = ah6Graph ∧
    ∀ w ∉ Set.range X,
      ah6PairDeg G X 0 1 w % 2 = ah6PairDeg G X 2 3 w % 2 ∧
      ah6PairDeg G X 2 3 w % 2 = ah6PairDeg G X 4 5 w % 2

@[simp] theorem isAH6SwitchingTriple_iff {W : Type*} (G : SimpleGraph W)
    [DecidableRel G.Adj] (X : Fin 6 ↪ W) :
    IsAH6SwitchingTriple G X ↔
      G.comap X = ah6Graph ∧
        ∀ w ∉ Set.range X,
          ((if G.Adj (X 0) w then 1 else 0) + (if G.Adj (X 1) w then 1 else 0)) % 2 =
            ((if G.Adj (X 2) w then 1 else 0) + (if G.Adj (X 3) w then 1 else 0)) % 2 ∧
          ((if G.Adj (X 2) w then 1 else 0) + (if G.Adj (X 3) w then 1 else 0)) % 2 =
            ((if G.Adj (X 4) w then 1 else 0) + (if G.Adj (X 5) w then 1 else 0)) % 2 := by rfl

private def ah6CrossAdj {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (X : Fin 6 ↪ W) (u w : W) : Prop :=
  if ah6PairDeg G X 0 1 w = 1 ∧ ah6PairDeg G X 2 3 w = 1 ∧ ah6PairDeg G X 4 5 w = 1 then
    ∃ i : Fin 6, X i = u ∧ G.Adj (X (ah6ShiftPerm.symm i)) w
  else G.Adj u w

/-- Combinatorial `AH_6`-switched graph (`\label{thm:ahswitching}`, lines 232–253). -/
def ah6Switch {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (X : Fin 6 ↪ W) : SimpleGraph W where
  Adj u v :=
    if u ∈ Set.range X then
      if v ∈ Set.range X then ∃ i j : Fin 6, X i = u ∧ X j = v ∧ ah6SwitchedGraph.Adj i j
      else ah6CrossAdj G X u v
    else if v ∈ Set.range X then ah6CrossAdj G X v u else G.Adj u v
  symm := ⟨fun u v huv ↦ by
    by_cases hu : u ∈ Set.range X <;> by_cases hv : v ∈ Set.range X <;>
      simp only [hu, hv, ↓reduceIte] at huv ⊢
    · obtain ⟨i, j, rfl, rfl, h⟩ := huv; exact ⟨j, i, rfl, rfl, ah6SwitchedGraph.adj_symm h⟩
    · exact huv
    · exact huv
    · exact G.adj_symm huv⟩
  loopless := ⟨fun u hu ↦ by
    by_cases h1 : u ∈ Set.range X <;> simp only [h1, ↓reduceIte] at hu
    · obtain ⟨i, j, hi, hj, hadj⟩ := hu; obtain rfl := X.injective (hi.trans hj.symm)
      exact ah6SwitchedGraph.loopless.irrefl i hadj
    · exact G.loopless.irrefl u hu⟩

private lemma ah6Switch_adj_range {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (X : Fin 6 ↪ W) (i j : Fin 6) :
    (ah6Switch G X).Adj (X i) (X j) ↔ ah6SwitchedGraph.Adj i j := by
  simp only [ah6Switch, Set.mem_range_self, ↓reduceIte]
  exact ⟨fun ⟨a, b, ha, hb, h⟩ ↦ X.injective ha ▸ X.injective hb ▸ h, fun h ↦ ⟨i, j, rfl, rfl, h⟩⟩

private lemma ah6Switch_adj_outside_left {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (X : Fin 6 ↪ W) (i : Fin 6) {w : W} (hw : w ∉ Set.range X) :
    (ah6Switch G X).Adj (X i) w ↔
      if ah6PairDeg G X 0 1 w = 1 ∧ ah6PairDeg G X 2 3 w = 1 ∧ ah6PairDeg G X 4 5 w = 1 then
        G.Adj (X (ah6ShiftPerm.symm i)) w
      else G.Adj (X i) w := by
  simp only [ah6Switch, ah6CrossAdj, Set.mem_range_self, hw, ↓reduceIte]
  split_ifs <;> [exact ⟨fun ⟨a, ha, h⟩ ↦ X.injective ha ▸ h, fun h ↦ ⟨i, rfl, h⟩⟩; rfl]

private lemma ah6Switch_adj_outside {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (X : Fin 6 ↪ W) {u v : W} (hu : u ∉ Set.range X)
    (hv : v ∉ Set.range X) : (ah6Switch G X).Adj u v ↔ G.Adj u v := by
  simp only [ah6Switch, hu, hv, ↓reduceIte]

private lemma ah6Int_respecting_bool6 :
    ∀ b0 b1 b2 b3 b4 b5 : Bool, let b : Fin 6 → Bool := ![b0, b1, b2, b3, b4, b5]
      ((∀ j : Fin 6, (qAH6Intᵀ *ᵥ fun k ↦ if b k then (1 : ℤ) else 0) j = 0 ∨
          (qAH6Intᵀ *ᵥ fun k ↦ if b k then (1 : ℤ) else 0) j = 2) ↔
        ((if b 0 then 1 else 0) + (if b 1 then 1 else 0)) % 2 =
          ((if b 2 then 1 else 0) + (if b 3 then 1 else 0)) % 2 ∧
        ((if b 2 then 1 else 0) + (if b 3 then 1 else 0)) % 2 =
          ((if b 4 then 1 else 0) + (if b 5 then 1 else 0)) % 2) ∧
      ((∀ j : Fin 6, (qAH6Intᵀ *ᵥ fun k ↦ if b k then (1 : ℤ) else 0) j = 0 ∨
          (qAH6Intᵀ *ᵥ fun k ↦ if b k then (1 : ℤ) else 0) j = 2) →
        ∀ i : Fin 6, (qAH6Intᵀ *ᵥ fun k ↦ if b k then (1 : ℤ) else 0) i =
          if ((if b 0 then 1 else 0) + (if b 1 then 1 else 0) = 1 ∧
              (if b 2 then 1 else 0) + (if b 3 then 1 else 0) = 1 ∧
              (if b 4 then 1 else 0) + (if b 5 then 1 else 0) = 1) then
            (if b (i + 2) then 2 else 0) else (if b i then 2 else 0)) := by decide

private lemma ah6_respectingBools_spec (b : Fin 6 → Bool) :
    (b ∈ qAH6Rat.ratRespectingBools ↔
      ((if b 0 then 1 else 0) + (if b 1 then 1 else 0)) % 2 =
        ((if b 2 then 1 else 0) + (if b 3 then 1 else 0)) % 2 ∧
      ((if b 2 then 1 else 0) + (if b 3 then 1 else 0)) % 2 =
        ((if b 4 then 1 else 0) + (if b 5 then 1 else 0)) % 2) ∧
    (b ∈ qAH6Rat.ratRespectingBools → ∀ i : Fin 6,
      (qAH6Ratᵀ *ᵥ fun k ↦ if b k then (1 : ℚ) else 0) i =
        if ((if b 0 then 1 else 0) + (if b 1 then 1 else 0) = 1 ∧
            (if b 2 then 1 else 0) + (if b 3 then 1 else 0) = 1 ∧
            (if b 4 then 1 else 0) + (if b 5 then 1 else 0) = 1) then
          (if b (ah6ShiftPerm.symm i) then 1 else 0) else (if b i then 1 else 0)) := by
  have hb : b = ![b 0, b 1, b 2, b 3, b 4, b 5] := funext fun k ↦ by fin_cases k <;> rfl
  have hmem := halfInt_mem_ratRespectingBools_iff qAH6Rat_eq b
  obtain ⟨h1, h2⟩ := ah6Int_respecting_bool6 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
  rw [← hb] at h1 h2; refine ⟨hmem.trans h1, fun hm i ↦ ?_⟩
  rw [halfInt_transpose_mulVec_apply qAH6Rat_eq, h2 (hmem.mp hm) i, ah6ShiftPerm_symm_apply]
  split_ifs <;> simp

theorem isAH6SwitchingTriple_iff_hasQGammaSwitchingTuple {W : Type*}
    (G : SimpleGraph W) [DecidableRel G.Adj] (X : Fin 6 ↪ W) :
    IsAH6SwitchingTriple G X ↔ G.HasQGammaSwitchingTuple qAH6 ah6Graph X := by
  classical
  rw [isAH6SwitchingTriple_iff, SimpleGraph.hasQGammaSwitchingTuple_iff,
    SimpleGraph.hasQSwitchingTuple_iff]
  refine and_congr_right fun hcom ↦ ⟨fun hdeg ↦ ⟨isSwitchingGraph_comap_of_mem hcom
    ah6Graph_mem_switchingGraphs_qAH6, fun w hw ↦ ?_⟩, fun ⟨_, hres⟩ w hw ↦ ?_⟩
  · rw [qAH6_def, isRespectingVec_rat_iff]
    exact ⟨isBinaryVec_adj G X w, (ah6_respectingBools_spec _).1.mpr (by
      simpa [Matrix.binaryVecEquivBool_apply] using hdeg w hw)⟩
  · obtain ⟨_, hmem⟩ := (isRespectingVec_rat_iff qAH6Rat).mp (by simpa [qAH6_def] using hres w hw)
    simpa [Matrix.binaryVecEquivBool_apply] using (ah6_respectingBools_spec _).1.mp hmem

/-- Theorem 7 (`\label{thm:ahswitching}`): `ah6Switch = qSwitch` and `ℝ`-cospectrality. -/
theorem ah6Switch_eq_qSwitch {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {X : Fin 6 ↪ W} (hAH : IsAH6SwitchingTriple G X) :
    ah6Switch G X = G.qSwitch qAH6 X := by
  refine eq_qSwitch_of_cases (fun i j ↦ ?_) (fun i w hw ↦ ?_) (fun u hu v hv ↦ ?_)
  · rw [ah6Switch_adj_range]
    exact (comap_qSwitch_adj_of_switchedAdjMatrix hAH.1 ah6_switchedAdjMatrix i j).symm
  · rw [SimpleGraph.qSwitch_adj_tuple_outside G qAH6 X i hw, ah6Switch_adj_outside_left _ _ i hw]
    have hbin := isBinaryVec_adj G X w
    have hmem := (ah6_respectingBools_spec (Matrix.binaryVecEquivBool ⟨_, hbin⟩)).1.mpr (by
      simpa [ah6PairDeg, Matrix.binaryVecEquivBool_apply] using hAH.2 w hw)
    have hmul := mulVec_rat_bool_apply qAH6Rat hbin i; rw [← qAH6_def] at hmul
    rw [hmul, rat_cast_eq_one_iff, (ah6_respectingBools_spec _).2 hmem i]
    have hbt : ∀ k : Fin 6, (if Matrix.binaryVecEquivBool ⟨_, hbin⟩ k then (1 : ℕ) else 0) =
        if G.Adj (X k) w then 1 else 0 := fun k ↦ by simp [Matrix.binaryVecEquivBool_apply]
    have hbtQ : ∀ k : Fin 6, (if Matrix.binaryVecEquivBool ⟨_, hbin⟩ k then (1 : ℚ) else 0) =
        if G.Adj (X k) w then 1 else 0 := fun k ↦ by simp [Matrix.binaryVecEquivBool_apply]
    simp only [hbt, hbtQ]; dsimp only [ah6PairDeg]
    by_cases hP :
        ((if G.Adj (X 0) w then (1 : ℕ) else 0) + (if G.Adj (X 1) w then 1 else 0) = 1 ∧
         (if G.Adj (X 2) w then (1 : ℕ) else 0) + (if G.Adj (X 3) w then 1 else 0) = 1 ∧
         (if G.Adj (X 4) w then (1 : ℕ) else 0) + (if G.Adj (X 5) w then 1 else 0) = 1) <;>
      simp [hP]
  · rw [SimpleGraph.qSwitch_adj_outside G qAH6 X hu hv, ah6Switch_adj_outside _ _ hu hv]

theorem areRCospectral_ah6Switch {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {X : Fin 6 ↪ W} (hAH : IsAH6SwitchingTriple G X)
    [DecidableRel (ah6Switch G X).Adj] : G.AreRCospectral (ah6Switch G X) :=
  areRCospectral_of_eq_qSwitch qAH6_isRegularOrthogonal
    ((isAH6SwitchingTriple_iff_hasQGammaSwitchingTuple G X).mp hAH).2 (ah6Switch_eq_qSwitch hAH)

theorem areCospectral_ah6Switch {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {X : Fin 6 ↪ W} (hAH : IsAH6SwitchingTriple G X)
    [DecidableRel (ah6Switch G X).Adj] : G.AreCospectral (ah6Switch G X) :=
  (areRCospectral_ah6Switch hAH).areCospectral

/-! ### 2. Fano Switching Matrix and Theorem 8 (`thm:fano`, lines 259–359) -/

private def qFanoInt : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-1,  1,  1,  0,  1,  0,  0; 0, -1,  1,  1,  0,  1,  0; 0,  0, -1,  1,  1,  0,  1;
      1,  0,  0, -1,  1,  1,  0; 0,  1,  0,  0, -1,  1,  1; 1,  0,  1,  0,  0, -1,  1;
      1,  1,  0,  1,  0,  0, -1]

/-- Rational Fano switching matrix of level `2` (`paper_enumeration.tex`, lines 348–358). -/
def qFanoRat : Matrix (Fin 7) (Fin 7) ℚ :=
  !![-1/2,  1/2,  1/2,    0,  1/2,    0,    0;    0, -1/2,  1/2,  1/2,    0,  1/2,    0;
        0,    0, -1/2,  1/2,  1/2,    0,  1/2;  1/2,    0,    0, -1/2,  1/2,  1/2,    0;
        0,  1/2,    0,    0, -1/2,  1/2,  1/2;  1/2,    0,  1/2,    0,    0, -1/2,  1/2;
      1/2,  1/2,    0,  1/2,    0,    0, -1/2]

/-- Real Fano switching matrix. -/
noncomputable def qFano : Matrix (Fin 7) (Fin 7) ℝ := qFanoRat.map (Rat.castHom ℝ)

theorem qFano_def : qFano = qFanoRat.map (Rat.castHom ℝ) := by rfl

private lemma qFanoRat_eq : qFanoRat = (1 / 2 : ℚ) • qFanoInt.map (Int.castRingHom ℚ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qFanoRat, qFanoInt] <;> norm_num

/-- Entrywise half-integer representation of `qFanoRat`. -/
theorem qFanoRat_entry_eq (i j : Fin 7) :
    qFanoRat i j =
      (1 / 2 : ℚ) *
        ((!![-1,  1,  1,  0,  1,  0,  0; 0, -1,  1,  1,  0,  1,  0;
              0,  0, -1,  1,  1,  0,  1; 1,  0,  0, -1,  1,  1,  0;
              0,  1,  0,  0, -1,  1,  1; 1,  0,  1,  0,  0, -1,  1;
              1,  1,  0,  1,  0,  0, -1] :
            Matrix (Fin 7) (Fin 7) ℤ) i j : ℚ) := by
  fin_cases i <;> fin_cases j <;> simp [qFanoRat] <;> norm_num

private lemma qFanoInt_mul_transpose : qFanoInt * qFanoIntᵀ = (4 : ℤ) • 1 := by decide
private lemma qFanoInt_rowSum : ∀ i : Fin 7, ∑ j : Fin 7, qFanoInt i j = 2 := by decide
private lemma qFanoInt_has_one : ∀ c : Fin 7, ∃ r : Fin 7, qFanoInt r c = 1 := by decide

theorem qFano_isRegularOrthogonal : qFano.IsRegularOrthogonal :=
  isRegularOrthogonal_halfInt qFanoRat_eq qFanoInt_mul_transpose qFanoInt_rowSum

theorem qFano_hasNoIntegralCols : qFano.HasNoIntegralCols :=
  hasNoIntegralCols_halfInt qFanoRat_eq qFanoInt_has_one

theorem qFano_isQSwitchingMatrix : IsQSwitchingMatrix qFano :=
  (isQSwitchingMatrix_iff _).mpr
    ⟨qFano_isRegularOrthogonal.mem_orthogonalGroup, qFano_hasNoIntegralCols⟩

/-- Cyclic shift `v_i ↦ v_{i + 1 mod 7}` on `Fin 7` (line 260). -/
def fanoShift : Equiv.Perm (Fin 7) := Equiv.addRight (1 : Fin 7)

@[simp] theorem fanoShift_apply (i : Fin 7) : fanoShift i = i + 1 := by rfl

theorem fanoShift_pow_apply (n : ℕ) (x : Fin 7) : (fanoShift ^ n) x = x + Fin.ofNat 7 n := by
  induction n with
  | zero => simp [Fin.ofNat]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, fanoShift_apply, add_assoc]
    congr 1; apply Fin.ext; simp [Fin.val_add, Fin.ofNat]

/-- Fano plane lines `ℓ_i = π^i({0, 1, 3})` on `Fin 7` (line 260). -/
def fanoLine (i : Fin 7) : Finset (Fin 7) := ({0, 1, 3} : Finset (Fin 7)).image (fanoShift ^ i.1)

/-- Fano plane ovals `𝒪_i = π^i({2, 4, 5})` on `Fin 7` (line 260). -/
def fanoOval (i : Fin 7) : Finset (Fin 7) := ({2, 4, 5} : Finset (Fin 7)).image (fanoShift ^ i.1)

private lemma mem_fanoImage_iff (a b c i k : Fin 7) :
    k ∈ ({a, b, c} : Finset (Fin 7)).image (fanoShift ^ i.1) ↔
      k = i + a ∨ k = i + b ∨ k = i + c := by
  have hi : Fin.ofNat 7 i.1 = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, fanoShift_pow_apply, hi]
  exact ⟨fun ⟨x, hx, h⟩ ↦ by rcases hx with rfl | rfl | rfl <;> simp [← h, add_comm],
    by rintro (rfl | rfl | rfl) <;>
      [exact ⟨a, Or.inl rfl, by simp [add_comm]⟩;
       exact ⟨b, Or.inr (Or.inl rfl), by simp [add_comm]⟩;
       exact ⟨c, Or.inr (Or.inr rfl), by simp [add_comm]⟩]⟩

@[simp] theorem mem_fanoLine_iff (i k : Fin 7) :
    k ∈ fanoLine i ↔ k = i ∨ k = i + 1 ∨ k = i + 3 := by
  simpa [fanoLine] using mem_fanoImage_iff 0 1 3 i k

@[simp] theorem mem_fanoOval_iff (i k : Fin 7) :
    k ∈ fanoOval i ↔ k = i + 2 ∨ k = i + 4 ∨ k = i + 5 := mem_fanoImage_iff 2 4 5 i k

theorem card_fanoLine (i : Fin 7) : (fanoLine i).card = 3 := by
  rw [fanoLine, Finset.card_image_of_injective _ (fanoShift ^ i.1).injective]; decide

theorem fanoLine_injective : Function.Injective fanoLine := fun j l hjl ↦ by
  have hmem : ∀ a b : Fin 7,
      (∀ k : Fin 7, (k = a ∨ k = a + 1 ∨ k = a + 3) ↔ (k = b ∨ k = b + 1 ∨ k = b + 3)) →
        a = b := by decide
  exact hmem j l fun k ↦ by simpa [mem_fanoLine_iff] using Finset.ext_iff.mp hjl k

/-- Graph `(a)` on `C` (7-cycle, lines 279–285). -/
def fanoGraphA : SimpleGraph (Fin 7) :=
  graphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0)]

theorem fanoGraphA_adj (u v : Fin 7) :
    fanoGraphA.Adj u v ↔
      u ≠ v ∧ ((u, v) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0)] ∨
        (v, u) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0)]) :=
  graphOfEdges_adj _ u v

instance instDecidableRelFanoGraphAAdj : DecidableRel fanoGraphA.Adj :=
  fun u v ↦ decidable_of_iff _ (fanoGraphA_adj u v).symm

/-- Graph `(b)` on `C` (10 edges, lines 302–304). -/
def fanoGraphB : SimpleGraph (Fin 7) :=
  graphOfEdges [(3, 2), (3, 4), (5, 0), (5, 2), (5, 4), (6, 0), (6, 1), (6, 2), (6, 3), (6, 5)]

theorem fanoGraphB_adj (u v : Fin 7) :
    fanoGraphB.Adj u v ↔
      u ≠ v ∧
        ((u, v) ∈ [(3, 2), (3, 4), (5, 0), (5, 2), (5, 4),
            (6, 0), (6, 1), (6, 2), (6, 3), (6, 5)] ∨
         (v, u) ∈ [(3, 2), (3, 4), (5, 0), (5, 2), (5, 4),
            (6, 0), (6, 1), (6, 2), (6, 3), (6, 5)]) := graphOfEdges_adj _ u v

instance instDecidableRelFanoGraphBAdj : DecidableRel fanoGraphB.Adj :=
  fun u v ↦ decidable_of_iff _ (fanoGraphB_adj u v).symm

/-- Switched graph `(b)` on `C` (10 edges, lines 330–332). -/
def fanoGraphBSwitched : SimpleGraph (Fin 7) :=
  graphOfEdges [(3, 2), (3, 4), (1, 2), (1, 4), (1, 6), (0, 1), (0, 3), (0, 4), (0, 5), (0, 6)]

theorem fanoGraphBSwitched_adj (u v : Fin 7) :
    fanoGraphBSwitched.Adj u v ↔
      u ≠ v ∧
        ((u, v) ∈ [(3, 2), (3, 4), (1, 2), (1, 4), (1, 6),
            (0, 1), (0, 3), (0, 4), (0, 5), (0, 6)] ∨
         (v, u) ∈ [(3, 2), (3, 4), (1, 2), (1, 4), (1, 6),
            (0, 1), (0, 3), (0, 4), (0, 5), (0, 6)]) := graphOfEdges_adj _ u v

instance instDecidableRelFanoGraphBSwitchedAdj : DecidableRel fanoGraphBSwitched.Adj :=
  fun u v ↦ decidable_of_iff _ (fanoGraphBSwitched_adj u v).symm

theorem fanoGraphA_ne_fanoGraphB : fanoGraphA ≠ fanoGraphB := fun h ↦
  mt (fanoGraphB_adj 0 1).mp (by decide) (h ▸ (fanoGraphA_adj 0 1).mpr (by decide))

private lemma qFanoInt_conj_A :
    qFanoIntᵀ * edgesAdjInt [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0)] * qFanoInt =
      (4 : ℤ) • edgesAdjInt [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0)] := by decide

private lemma qFanoInt_conj_B :
    qFanoIntᵀ * edgesAdjInt [(3, 2), (3, 4), (5, 0), (5, 2), (5, 4),
          (6, 0), (6, 1), (6, 2), (6, 3), (6, 5)] * qFanoInt =
      (4 : ℤ) • edgesAdjInt [(3, 2), (3, 4), (1, 2), (1, 4), (1, 6),
          (0, 1), (0, 3), (0, 4), (0, 5), (0, 6)] := by decide

private lemma fanoA_switchedAdjMatrix :
    Matrix.switchedAdjMatrix qFano fanoGraphA = fanoGraphA.adjMatrix ℝ :=
  qFano_def ▸ switchedAdjMatrix_halfInt qFanoRat_eq fanoGraphA_adj fanoGraphA_adj qFanoInt_conj_A

private lemma fanoB_switchedAdjMatrix :
    Matrix.switchedAdjMatrix qFano fanoGraphB = fanoGraphBSwitched.adjMatrix ℝ :=
  qFano_def ▸
    switchedAdjMatrix_halfInt qFanoRat_eq fanoGraphB_adj fanoGraphBSwitched_adj qFanoInt_conj_B

theorem fanoGraphA_mem_switchingGraphs_qFano : fanoGraphA ∈ switchingGraphs qFano := by
  rw [mem_switchingGraphs_iff, Matrix.isSwitchingGraph_iff, fanoA_switchedAdjMatrix]
  exact SimpleGraph.isAdjMatrix_adjMatrix ℝ fanoGraphA

theorem fanoGraphA_compl_mem_switchingGraphs_qFano : fanoGraphAᶜ ∈ switchingGraphs qFano :=
  (mem_switchingGraphs_iff _ _).mpr
    (((mem_switchingGraphs_iff _ _).mp fanoGraphA_mem_switchingGraphs_qFano).compl
      qFano_isRegularOrthogonal)

theorem fanoGraphB_mem_switchingGraphs_qFano : fanoGraphB ∈ switchingGraphs qFano := by
  rw [mem_switchingGraphs_iff, Matrix.isSwitchingGraph_iff, fanoB_switchedAdjMatrix]
  exact SimpleGraph.isAdjMatrix_adjMatrix ℝ fanoGraphBSwitched

theorem fanoGraphB_compl_mem_switchingGraphs_qFano : fanoGraphBᶜ ∈ switchingGraphs qFano :=
  (mem_switchingGraphs_iff _ _).mpr
    (((mem_switchingGraphs_iff _ _).mp fanoGraphB_mem_switchingGraphs_qFano).compl
      qFano_isRegularOrthogonal)

private def boolSet (b : Fin 7 → Bool) : Finset (Fin 7) := Finset.univ.filter fun k ↦ b k = true

private lemma boolSet_eq_fanoLine_iff (b : Fin 7 → Bool) (i : Fin 7) :
    boolSet b = fanoLine i ↔ ∀ k : Fin 7, b k = decide (k = i ∨ k = i + 1 ∨ k = i + 3) := by
  rw [Finset.ext_iff]; exact forall_congr' fun k ↦ by
    simp only [boolSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_fanoLine_iff]
    cases b k <;> simp

private lemma boolSet_eq_fanoLine_compl_iff (b : Fin 7 → Bool) (i : Fin 7) :
    boolSet b = (fanoLine i)ᶜ ↔ ∀ k : Fin 7, b k = !decide (k = i ∨ k = i + 1 ∨ k = i + 3) := by
  rw [Finset.ext_iff]; exact forall_congr' fun k ↦ by
    simp only [boolSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      mem_fanoLine_iff]; cases b k <;> simp

private lemma fano_bool7_four_no_line_iff :
    ∀ b0 b1 b2 b3 b4 b5 b6 : Bool, let b : Fin 7 → Bool := ![b0, b1, b2, b3, b4, b5, b6]
      ((∑ k : Fin 7, if b k then (1 : ℕ) else 0) = 4 ∧
        ∀ i : Fin 7, ∃ k : Fin 7, (k = i ∨ k = i + 1 ∨ k = i + 3) ∧ b k = false) ↔
        ∃ i : Fin 7, ∀ k : Fin 7, b k = !decide (k = i ∨ k = i + 1 ∨ k = i + 3) := by decide

private lemma fano_bool_four_no_line_iff (b : Fin 7 → Bool) :
    ((boolSet b).card = 4 ∧ ∀ i : Fin 7, ¬ fanoLine i ⊆ boolSet b) ↔
      ∃ i : Fin 7, boolSet b = (fanoLine i)ᶜ := by
  have hb : b = ![b 0, b 1, b 2, b 3, b 4, b 5, b 6] := funext fun k ↦ by fin_cases k <;> rfl
  have hsub : (∀ i : Fin 7, ¬ fanoLine i ⊆ boolSet b) ↔
      ∀ i : Fin 7, ∃ k : Fin 7, (k = i ∨ k = i + 1 ∨ k = i + 3) ∧ b k = false :=
    forall_congr' fun i ↦ by simp only [Finset.not_subset, boolSet, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_fanoLine_iff, Bool.not_eq_true]
  rw [show (boolSet b).card = ∑ k : Fin 7, if b k then (1 : ℕ) else 0 by
    simp [boolSet, Finset.sum_boole], hsub]; simp_rw [boolSet_eq_fanoLine_compl_iff]
  have hdec := fano_bool7_four_no_line_iff (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6)
  rwa [← hb] at hdec

/-- In `PG(2, 2)`, a `4`-subset contains no Fano line iff it is the complement of a Fano line. -/
theorem fano_four_subset_no_line_iff_compl (S : Finset (Fin 7)) :
    (S.card = 4 ∧ ∀ i : Fin 7, ¬ fanoLine i ⊆ S) ↔ ∃ i : Fin 7, S = (fanoLine i)ᶜ := by
  let b : Fin 7 → Bool := fun k ↦ decide (k ∈ S)
  simpa [show boolSet b = S by ext k; simp [boolSet, b]] using fano_bool_four_no_line_iff b

private lemma fanoInt_respecting_bool7 :
    ∀ b0 b1 b2 b3 b4 b5 b6 : Bool, let b : Fin 7 → Bool := ![b0, b1, b2, b3, b4, b5, b6]
      ((∀ j : Fin 7, (qFanoIntᵀ *ᵥ fun k ↦ if b k then (1 : ℤ) else 0) j = 0 ∨
          (qFanoIntᵀ *ᵥ fun k ↦ if b k then (1 : ℤ) else 0) j = 2) ↔
        (∀ k : Fin 7, b k = false) ∨ (∀ k : Fin 7, b k = true) ∨
        ∃ i : Fin 7, (∀ k : Fin 7, b k = decide (k = i ∨ k = i + 1 ∨ k = i + 3)) ∨
          (∀ k : Fin 7, b k = !decide (k = i ∨ k = i + 1 ∨ k = i + 3))) ∧
      ((∀ j : Fin 7, (qFanoIntᵀ *ᵥ fun k ↦ if b k then (1 : ℤ) else 0) j = 0 ∨
          (qFanoIntᵀ *ᵥ fun k ↦ if b k then (1 : ℤ) else 0) j = 2) →
        ∀ j : Fin 7, (qFanoIntᵀ *ᵥ fun k ↦ if b k then (1 : ℤ) else 0) j = 2 ↔
          ((∀ k : Fin 7, b k = true) ∨ ∃ i : Fin 7,
            ((∀ k : Fin 7, b k = decide (k = i ∨ k = i + 1 ∨ k = i + 3)) ∧
              (j = i + 2 ∨ j = i + 4 ∨ j = i + 5)) ∨
            ((∀ k : Fin 7, b k = !decide (k = i ∨ k = i + 1 ∨ k = i + 3)) ∧
              ¬ (j = i + 2 ∨ j = i + 4 ∨ j = i + 5)))) := by decide

private lemma fano_respectingBools_spec (b : Fin 7 → Bool) :
    (b ∈ qFanoRat.ratRespectingBools ↔
      boolSet b = ∅ ∨ boolSet b = Finset.univ ∨
      ∃ i : Fin 7, boolSet b = fanoLine i ∨ boolSet b = (fanoLine i)ᶜ) ∧
    (b ∈ qFanoRat.ratRespectingBools → ∀ j : Fin 7,
      (qFanoRatᵀ *ᵥ fun k ↦ if b k then (1 : ℚ) else 0) j = 1 ↔
        (boolSet b = Finset.univ ∨
         ∃ i : Fin 7, (boolSet b = fanoLine i ∧ j ∈ fanoOval i) ∨
           (boolSet b = (fanoLine i)ᶜ ∧ j ∉ fanoOval i))) := by
  have hb : b = ![b 0, b 1, b 2, b 3, b 4, b 5, b 6] := funext fun k ↦ by fin_cases k <;> rfl
  have hmem := halfInt_mem_ratRespectingBools_iff qFanoRat_eq b
  have h0 : boolSet b = ∅ ↔ ∀ k : Fin 7, b k = false := by
    rw [Finset.eq_empty_iff_forall_notMem]; simp [boolSet]
  have h1 : boolSet b = Finset.univ ↔ ∀ k : Fin 7, b k = true := by
    rw [Finset.eq_univ_iff_forall]; simp [boolSet]
  obtain ⟨hA, hB⟩ := fanoInt_respecting_bool7 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6)
  rw [← hb] at hA hB; refine ⟨?_, fun hm j ↦ ?_⟩
  · rw [hmem, h0, h1]
    simpa only [boolSet_eq_fanoLine_iff, boolSet_eq_fanoLine_compl_iff] using hA
  · rw [halfInt_transpose_mulVec_apply qFanoRat_eq, half_rat_eq_one_iff, hB (hmem.mp hm) j, h1]
    simp only [boolSet_eq_fanoLine_iff, boolSet_eq_fanoLine_compl_iff, mem_fanoOval_iff]

/-- Combinatorial Fano switching condition (`\label{thm:fano}`, lines 261–313). -/
def IsFanoSwitchingSet {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (X : Fin 7 ↪ W) : Prop :=
  (G.comap X = fanoGraphA ∨ G.comap X = fanoGraphB) ∧
    ∀ w ∉ Set.range X,
      let S := Finset.univ.filter fun k : Fin 7 ↦ G.Adj (X k) w
      S = ∅ ∨ S = Finset.univ ∨
        (S.card = 3 ∧ ∃ i : Fin 7, S ⊆ fanoLine i) ∨
        (S.card = 4 ∧ ∀ i : Fin 7, ¬ fanoLine i ⊆ S)

@[simp] theorem isFanoSwitchingSet_iff {W : Type*} (G : SimpleGraph W)
    [DecidableRel G.Adj] (X : Fin 7 ↪ W) :
    IsFanoSwitchingSet G X ↔
      (G.comap X = fanoGraphA ∨ G.comap X = fanoGraphB) ∧
        ∀ w ∉ Set.range X,
          let S := Finset.univ.filter fun k : Fin 7 ↦ G.Adj (X k) w
          S = ∅ ∨ S = Finset.univ ∨
            (S.card = 3 ∧ ∃ i : Fin 7, S ⊆ fanoLine i) ∨
            (S.card = 4 ∧ ∀ i : Fin 7, ¬ fanoLine i ⊆ S) := by rfl

private def fanoCrossAdj {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (X : Fin 7 ↪ W) (u w : W) : Prop :=
  let S := Finset.univ.filter fun k : Fin 7 ↦ G.Adj (X k) w
  if hline : ∃ i : Fin 7, S = fanoLine i then
    ∃ k : Fin 7, X k = u ∧ k ∈ fanoOval hline.choose
  else if hcompl : ∃ i : Fin 7, S = (fanoLine i)ᶜ then
    ∃ k : Fin 7, X k = u ∧ k ∉ fanoOval hcompl.choose
  else G.Adj u w

/-- Combinatorial Fano switched graph (`\label{thm:fano}`, lines 314–333). -/
def fanoSwitch {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (X : Fin 7 ↪ W) : SimpleGraph W where
  Adj u v :=
    if u ∈ Set.range X then
      if v ∈ Set.range X then
        ∃ i j : Fin 7, X i = u ∧ X j = v ∧
          ((G.comap X = fanoGraphB ∧ fanoGraphBSwitched.Adj i j) ∨
           (G.comap X ≠ fanoGraphB ∧ fanoGraphA.Adj i j))
      else fanoCrossAdj G X u v
    else if v ∈ Set.range X then fanoCrossAdj G X v u else G.Adj u v
  symm := ⟨fun u v huv ↦ by
    by_cases hu : u ∈ Set.range X <;> by_cases hv : v ∈ Set.range X <;>
      simp only [hu, hv, ↓reduceIte] at huv ⊢
    · obtain ⟨i, j, rfl, rfl, h⟩ := huv; refine ⟨j, i, rfl, rfl, ?_⟩
      rcases h with ⟨hB, h⟩ | ⟨hB, h⟩
      · exact Or.inl ⟨hB, fanoGraphBSwitched.adj_symm h⟩
      · exact Or.inr ⟨hB, fanoGraphA.adj_symm h⟩
    · exact huv
    · exact huv
    · exact G.adj_symm huv⟩
  loopless := ⟨fun u hu ↦ by
    by_cases h1 : u ∈ Set.range X <;> simp only [h1, ↓reduceIte] at hu
    · obtain ⟨i, j, hi, hj, hadj⟩ := hu; obtain rfl := X.injective (hi.trans hj.symm)
      rcases hadj with ⟨_, h⟩ | ⟨_, h⟩
      · exact fanoGraphBSwitched.loopless.irrefl i h
      · exact fanoGraphA.loopless.irrefl i h
    · exact G.loopless.irrefl u hu⟩

private lemma fanoSwitch_adj_range {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (X : Fin 7 ↪ W) (i j : Fin 7) :
    (fanoSwitch G X).Adj (X i) (X j) ↔
      (G.comap X = fanoGraphB ∧ fanoGraphBSwitched.Adj i j) ∨
        (G.comap X ≠ fanoGraphB ∧ fanoGraphA.Adj i j) := by
  simp only [fanoSwitch, Set.mem_range_self, ↓reduceIte]
  exact ⟨fun ⟨a, b, ha, hb, h⟩ ↦ X.injective ha ▸ X.injective hb ▸ h, fun h ↦ ⟨i, j, rfl, rfl, h⟩⟩

private lemma fanoSwitch_adj_outside_left {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (X : Fin 7 ↪ W) (i : Fin 7) {w : W} (hw : w ∉ Set.range X) :
    (fanoSwitch G X).Adj (X i) w ↔
      let S := Finset.univ.filter fun k : Fin 7 ↦ G.Adj (X k) w
      if hline : ∃ j : Fin 7, S = fanoLine j then i ∈ fanoOval hline.choose
      else if hcompl : ∃ j : Fin 7, S = (fanoLine j)ᶜ then i ∉ fanoOval hcompl.choose
      else G.Adj (X i) w := by
  simp only [fanoSwitch, fanoCrossAdj, Set.mem_range_self, hw, ↓reduceIte]
  split_ifs <;> first | exact ⟨fun ⟨k, hk, ho⟩ ↦ X.injective hk ▸ ho, fun ho ↦ ⟨i, rfl, ho⟩⟩ | rfl

private lemma fanoSwitch_adj_outside {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (X : Fin 7 ↪ W) {u v : W} (hu : u ∉ Set.range X)
    (hv : v ∉ Set.range X) : (fanoSwitch G X).Adj u v ↔ G.Adj u v := by
  simp only [fanoSwitch, hu, hv, ↓reduceIte]

private lemma boolSet_adj_eq {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (X : Fin 7 ↪ W) (w : W) (hbin : Matrix.IsBinaryVec (fun k : Fin 7 ↦
      if G.Adj (X k) w then (1 : ℝ) else 0)) :
    boolSet (Matrix.binaryVecEquivBool ⟨_, hbin⟩) =
      Finset.univ.filter fun k : Fin 7 ↦ G.Adj (X k) w := by
  ext k; simp [boolSet, Matrix.binaryVecEquivBool_apply]

private lemma fano_outside_mem_ratRespectingBools {W : Type*} (G : SimpleGraph W)
    [DecidableRel G.Adj] {X : Fin 7 ↪ W} {w : W}
    (hw : let S := Finset.univ.filter fun k : Fin 7 ↦ G.Adj (X k) w
      S = ∅ ∨ S = Finset.univ ∨ (S.card = 3 ∧ ∃ i : Fin 7, S ⊆ fanoLine i) ∨
        (S.card = 4 ∧ ∀ i : Fin 7, ¬ fanoLine i ⊆ S))
    (hbin : Matrix.IsBinaryVec (fun k : Fin 7 ↦ if G.Adj (X k) w then (1 : ℝ) else 0)) :
    Matrix.binaryVecEquivBool ⟨_, hbin⟩ ∈ qFanoRat.ratRespectingBools := by
  rw [(fano_respectingBools_spec _).1, boolSet_adj_eq G X w hbin]
  rcases hw with h0 | h1 | ⟨hc, i, hi⟩ | h4
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr
      ⟨i, Or.inl (Finset.eq_of_subset_of_card_le hi (by rw [hc, card_fanoLine]))⟩)
  · obtain ⟨i, hi⟩ := (fano_four_subset_no_line_iff_compl _).mp h4
    exact Or.inr (Or.inr ⟨i, Or.inr hi⟩)

theorem IsFanoSwitchingSet.hasQSwitchingTuple {W : Type*} {G : SimpleGraph W}
    [DecidableRel G.Adj] {X : Fin 7 ↪ W} (hF : IsFanoSwitchingSet G X) :
    G.HasQSwitchingTuple qFano X := by
  classical
  rw [isFanoSwitchingSet_iff] at hF; obtain ⟨hG, hout⟩ := hF; refine ⟨?_, fun w hw ↦ ?_⟩
  · rcases hG with hA | hB
    · exact isSwitchingGraph_comap_of_mem hA fanoGraphA_mem_switchingGraphs_qFano
    · exact isSwitchingGraph_comap_of_mem hB fanoGraphB_mem_switchingGraphs_qFano
  · rw [qFano_def, isRespectingVec_rat_iff]
    exact ⟨isBinaryVec_adj G X w, fano_outside_mem_ratRespectingBools G (hout w hw) _⟩

theorem isFanoSwitchingSet_iff_hasQGammaSwitchingTuple {W : Type*}
    (G : SimpleGraph W) [DecidableRel G.Adj] (X : Fin 7 ↪ W) :
    IsFanoSwitchingSet G X ↔
      G.HasQGammaSwitchingTuple qFano fanoGraphA X ∨
        G.HasQGammaSwitchingTuple qFano fanoGraphB X := by
  classical
  refine ⟨fun hF ↦ ?_, ?_⟩
  · have hq := hF.hasQSwitchingTuple
    rcases ((isFanoSwitchingSet_iff G X).mp hF).1 with hA | hB
    · exact Or.inl ((SimpleGraph.hasQGammaSwitchingTuple_iff).mpr ⟨hA, hq⟩)
    · exact Or.inr ((SimpleGraph.hasQGammaSwitchingTuple_iff).mpr ⟨hB, hq⟩)
  · rintro (⟨hA, hq⟩ | ⟨hB, hq⟩) <;>
    · rw [isFanoSwitchingSet_iff]
      refine ⟨by first | exact Or.inl hA | exact Or.inr hB, fun w hw ↦ ?_⟩
      obtain ⟨hbin, hmem⟩ := (isRespectingVec_rat_iff qFanoRat).mp (by
        simpa [qFano_def] using hq.2 w hw)
      have hspec := (fano_respectingBools_spec _).1.mp hmem
      rw [boolSet_adj_eq G X w hbin] at hspec
      rcases hspec with h0 | h1 | ⟨i, hi | hi⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl ⟨by rw [hi, card_fanoLine i], i, hi.subset⟩))
      · exact Or.inr (Or.inr (Or.inr ((fano_four_subset_no_line_iff_compl _).mpr ⟨i, hi⟩)))

/-- Theorem 8 (`\label{thm:fano}`): `fanoSwitch = qSwitch` and `ℝ`-cospectrality. -/
theorem fanoSwitch_eq_qSwitch {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {X : Fin 7 ↪ W} (hF : IsFanoSwitchingSet G X) :
    fanoSwitch G X = G.qSwitch qFano X := by
  classical
  refine eq_qSwitch_of_cases (fun i j ↦ ?_) (fun i w hw ↦ ?_) (fun u hu v hv ↦ ?_)
  · rw [fanoSwitch_adj_range]
    rcases ((isFanoSwitchingSet_iff G X).mp hF).1 with hA | hB
    · have hne : G.comap X ≠ fanoGraphB := hA ▸ fanoGraphA_ne_fanoGraphB
      simp only [hne, false_and, ne_eq, not_false_eq_true, true_and, false_or]
      exact (comap_qSwitch_adj_of_switchedAdjMatrix hA fanoA_switchedAdjMatrix i j).symm
    · simp only [hB, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      exact (comap_qSwitch_adj_of_switchedAdjMatrix hB fanoB_switchedAdjMatrix i j).symm
  · rw [SimpleGraph.qSwitch_adj_tuple_outside G qFano X i hw,
      fanoSwitch_adj_outside_left _ _ i hw]
    have hbin := isBinaryVec_adj G X w
    have hmem := fano_outside_mem_ratRespectingBools G
      (((isFanoSwitchingSet_iff G X).mp hF).2 w hw) hbin
    have hmul := mulVec_rat_bool_apply qFanoRat hbin i; rw [← qFano_def] at hmul
    rw [hmul, rat_cast_eq_one_iff, (fano_respectingBools_spec _).2 hmem i,
      boolSet_adj_eq G X w hbin]; dsimp only
    have hc4 : ∀ j : Fin 7, (fanoLine j)ᶜ.card = 4 := fun j ↦ by
      have h := Finset.card_compl (fanoLine j); rw [card_fanoLine j, Fintype.card_fin] at h; omega
    split_ifs with hline hcompl
    · have hc := hline.choose_spec
      refine ⟨fun ho ↦ Or.inr ⟨hline.choose, Or.inl ⟨hc, ho⟩⟩, ?_⟩
      rintro (hu | ⟨j, ⟨hj, ho⟩ | ⟨hj, _⟩⟩)
      · have h3 := card_fanoLine hline.choose; rw [← hc, hu] at h3; simp at h3
      · exact fanoLine_injective (hj.symm.trans hc) ▸ ho
      · have h3 := card_fanoLine hline.choose; have h4 := hc4 j; rw [← hc, hj] at h3; omega
    · have hc := hcompl.choose_spec
      refine ⟨fun ho ↦ Or.inr ⟨hcompl.choose, Or.inr ⟨hc, ho⟩⟩, ?_⟩
      rintro (hu | ⟨j, ⟨hj, _⟩ | ⟨hj, ho⟩⟩)
      · have h4 := hc4 hcompl.choose; rw [← hc, hu] at h4; simp at h4
      · exact absurd ⟨j, hj⟩ hline
      · exact fanoLine_injective (compl_inj_iff.mp (hj.symm.trans hc)) ▸ ho
    · rw [(fano_respectingBools_spec _).1, boolSet_adj_eq G X w hbin] at hmem
      rcases hmem with h0 | h1 | ⟨j, hj | hj⟩
      · refine ⟨fun ha ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha⟩)
          (by rw [h0]; simp), ?_⟩
        rintro (hu | ⟨j, ⟨hj, _⟩ | ⟨hj, _⟩⟩)
        · exact absurd (by rw [← h0, hu]; exact Finset.mem_univ _
            : (⟨0, by decide⟩ : Fin 7) ∈ (∅ : Finset (Fin 7))) (by simp)
        · exact absurd ⟨j, hj⟩ hline
        · exact absurd ⟨j, hj⟩ hcompl
      · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ (Finset.mem_filter.mp
          (by rw [h1]; exact Finset.mem_univ i
            : i ∈ Finset.univ.filter fun k : Fin 7 ↦ G.Adj (X k) w)).2⟩
      · exact absurd ⟨j, hj⟩ hline
      · exact absurd ⟨j, hj⟩ hcompl
  · rw [SimpleGraph.qSwitch_adj_outside G qFano X hu hv, fanoSwitch_adj_outside _ _ hu hv]

theorem areRCospectral_fanoSwitch {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {X : Fin 7 ↪ W} (hF : IsFanoSwitchingSet G X)
    [DecidableRel (fanoSwitch G X).Adj] : G.AreRCospectral (fanoSwitch G X) :=
  areRCospectral_of_eq_qSwitch qFano_isRegularOrthogonal
    hF.hasQSwitchingTuple (fanoSwitch_eq_qSwitch hF)

theorem areCospectral_fanoSwitch {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {X : Fin 7 ↪ W} (hF : IsFanoSwitchingSet G X)
    [DecidableRel (fanoSwitch G X).Adj] : G.AreCospectral (fanoSwitch G X) :=
  (areRCospectral_fanoSwitch hF).areCospectral

end Papers.arxiv_2503_08627
