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
import Mathlib.Data.Nat.ModEq

/-!
# Section 2.2 Overview of Switching Methods (`GM_{2k}` and `WQH_{2k}`)

Formalizes the infinite switching families in Section 2.2 (`sec:switching`, lines 169–205) of
Abiad, van de Berg, and Simoens, *Counting cospectral graphs obtained via switching*
(`arXiv:2503.08627`; the sporadic `AH_6` and Fano switchings are in `SporadicSwitchings`):
1. `qGM`, `qWQH`: regular orthogonal matrices, non-integrality (`2 ≤ k`), equivalence (`k ≤ 2`),
   and inequivalence (`3 ≤ k`).
2. `householderMatrix`, `IsGMSwitchingSet` / `gmSwitch` (Theorem 5), and `IsWQHSwitchingPair` /
   `wqhSwitch` (Theorem 6) linked to `SimpleGraph.qSwitch`, `AreRCospectral`, and `AreCospectral`.

## Main declarations

- `Papers.«arxiv-2503.08627».qGMRat`, `Papers.«arxiv-2503.08627».qGM`,
  `Papers.«arxiv-2503.08627».qWQHRat`, `Papers.«arxiv-2503.08627».qWQH`,
  `Papers.«arxiv-2503.08627».areMatrixEquivalent_qWQH_qGM`,
  `Papers.«arxiv-2503.08627».not_areMatrixEquivalent_qWQH_qGM`,
  `Papers.«arxiv-2503.08627».householderMatrix`,
  `Papers.«arxiv-2503.08627».isSwitchingGraph_householderMatrix_iff`,
  `Papers.«arxiv-2503.08627».IsGMSwitchingSet`, `Papers.«arxiv-2503.08627».gmSwitch`,
  `Papers.«arxiv-2503.08627».gmSwitch_eq_qSwitch`,
  `Papers.«arxiv-2503.08627».IsWQHSwitchingPair`, `Papers.«arxiv-2503.08627».wqhSwitch`,
  `Papers.«arxiv-2503.08627».wqhSwitch_eq_qSwitch`

## Formalization notes

None in Section 2.2.
-/

public section

namespace Papers.arxiv_2503_08627

open scoped Matrix

/-! ### Private Helpers -/

private lemma not_intCast_of_mul_eq {d a : ℤ} {x : ℝ} (hd : (d : ℝ) * x = a)
    (hnd : ¬ d ∣ a) : ¬ ∃ z : ℤ, x = (z : ℝ) := fun ⟨z, hz⟩ ↦
  hnd ⟨z, (Int.cast_injective (by push_cast; rw [← hz]; exact hd : ((d * z : ℤ) : ℝ) = a)).symm⟩

private lemma card_filter_lt (k : ℕ) :
    (Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k).card = k := by
  have himg : Finset.univ.filter (fun j : Fin (2 * k) ↦ j.1 < k) = Finset.univ.map
      ⟨fun j : Fin k ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext ⟨j, hj⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.ext_iff]; exact ⟨fun h ↦ ⟨⟨j, h⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_not_lt (k : ℕ) :
    (Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k).card = k := by
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
    (p := fun j : Fin (2 * k) ↦ j.1 < k)
  rw [card_filter_lt k, Finset.card_univ, Fintype.card_fin] at hc; omega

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

private lemma permMatrix_mul_apply {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (σ : Equiv.Perm n) (A : Matrix n n R) (i j : n) :
    (σ.permMatrix R * A) i j = A (σ i) j :=
  congrFun (Matrix.permMatrix_mulVec σ (v := fun x ↦ A x j)) i

private lemma isBinaryVec_adj {n : ℕ} {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (X : Fin n ↪ W) (w : W) :
    Matrix.IsBinaryVec (fun k : Fin n ↦ if G.Adj (X k) w then (1 : ℝ) else 0) :=
  fun k ↦ by dsimp only; split_ifs <;> simp

/-! ### 1. Matrices `qGM` and `qWQH` (`sec:switching`, lines 197–204) -/

/-- Rational Godsil–McKay switching matrix `Q_{GM_{2k}} = (1 / k) J_{2k} - I_{2k}`. -/
def qGMRat (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ :=
  Matrix.of fun i j ↦ if i = j then (1 : ℚ) / k - 1 else (1 : ℚ) / k
@[simp] theorem qGMRat_apply (k : ℕ) (i j : Fin (2 * k)) :
    qGMRat k i j = if i = j then (1 : ℚ) / k - 1 else (1 : ℚ) / k := by rfl
/-- Real Godsil–McKay switching matrix `Q_{GM_{2k}}`. -/
noncomputable def qGM (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  (qGMRat k).map (Rat.castHom ℝ)
@[simp] theorem qGM_apply (k : ℕ) (i j : Fin (2 * k)) :
    qGM k i j = if i = j then (1 : ℝ) / k - 1 else (1 : ℝ) / k := by
  by_cases hij : i = j <;> simp [qGM, qGMRat, hij]
/-- Symmetry of `qGM k`. -/
theorem qGM_transpose (k : ℕ) : (qGM k)ᵀ = qGM k := by
  ext i j; simp only [Matrix.transpose_apply, qGM_apply, eq_comm]
/-- Rational Wang–Qiu–Hu switching matrix `Q_{WQH_{2k}}`. -/
def qWQHRat (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℚ :=
  Matrix.of fun i j ↦
    if i = j then ((k : ℚ) - 1) / k
    else if (i.1 < k ↔ j.1 < k) then -(1 : ℚ) / k else (1 : ℚ) / k
@[simp] theorem qWQHRat_apply (k : ℕ) (i j : Fin (2 * k)) :
    qWQHRat k i j =
      if i = j then ((k : ℚ) - 1) / k
      else if (i.1 < k ↔ j.1 < k) then -(1 : ℚ) / k else (1 : ℚ) / k := by rfl
/-- Real Wang–Qiu–Hu switching matrix `Q_{WQH_{2k}}`. -/
noncomputable def qWQH (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  (qWQHRat k).map (Rat.castHom ℝ)
@[simp] theorem qWQH_apply (k : ℕ) (i j : Fin (2 * k)) :
    qWQH k i j =
      if i = j then ((k : ℝ) - 1) / k
      else if (i.1 < k ↔ j.1 < k) then -(1 : ℝ) / k else (1 : ℝ) / k := by
  by_cases hij : i = j
  · simp [qWQH, qWQHRat, hij]
  · by_cases hhalf : (i.1 < k ↔ j.1 < k) <;> simp [qWQH, qWQHRat, hij, hhalf]
/-- Symmetry of `qWQH k`. -/
theorem qWQH_transpose (k : ℕ) : (qWQH k)ᵀ = qWQH k := by
  ext i j; simp only [Matrix.transpose_apply, qWQH_apply, eq_comm, iff_comm]
/-- `qGM 2` coincides with `Matrix.qGM4`. -/
theorem qGM_two_eq_qGM4 : qGM 2 = Matrix.qGM4 := by
  ext i j; by_cases hij : i = j <;> simp [qGM_apply, hij]; norm_num
/-- Non-integrality of columns of `qGM k` for `2 ≤ k`. -/
theorem qGM_hasNoIntegralCols {k : ℕ} (hk : 2 ≤ k) : (qGM k).HasNoIntegralCols := fun j hj ↦ by
  have hnd : ¬ (k : ℤ) ∣ 1 := fun hd ↦ by have := Int.le_of_dvd one_pos hd; omega
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let i : Fin (2 * k) := ⟨if j.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hij : i ≠ j := fun heq ↦ by
    have hv := congrArg Fin.val heq; dsimp [i] at hv; split_ifs at hv <;> omega
  exact not_intCast_of_mul_eq (d := k) (a := 1) (by simp [hij, mul_inv_cancel₀ hk0]) hnd (hj i)
/-- Non-integrality of columns of `qWQH k` for `2 ≤ k`. -/
theorem qWQH_hasNoIntegralCols {k : ℕ} (hk : 2 ≤ k) : (qWQH k).HasNoIntegralCols := fun j hj ↦ by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnd1 : ¬ (k : ℤ) ∣ 1 := fun hd ↦ by have := Int.le_of_dvd one_pos hd; omega
  let i : Fin (2 * k) := ⟨if j.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hij : i ≠ j := fun heq ↦ by
    have hv := congrArg Fin.val heq; dsimp [i] at hv; split_ifs at hv <;> omega
  by_cases hhalf : (i.1 < k ↔ j.1 < k)
  · exact not_intCast_of_mul_eq (d := k) (a := -1) (by
      rw [qWQH_apply]; simp only [hij, hhalf, ↓reduceIte]; push_cast; field_simp [hk0])
      (fun hd ↦ hnd1 (Int.dvd_neg.mp hd)) (hj i)
  · exact not_intCast_of_mul_eq (d := k) (a := 1) (by
        rw [qWQH_apply]; simp only [hij, hhalf, ↓reduceIte]; push_cast; field_simp [hk0])
      hnd1 (hj i)
/-- Equivalence of `qWQH k` and `qGM k` for `k ≤ 2` (line 203). -/
theorem areMatrixEquivalent_qWQH_qGM {k : ℕ} (hk : k ≤ 2) :
    Matrix.AreMatrixEquivalent (qWQH k) (qGM k) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · exact ⟨1, 1, by ext i; exact i.elim0⟩
  · refine ⟨1, 1, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;> simp
  · let p : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    refine ⟨p, 1, ?_⟩; ext i j
    rw [Matrix.permMatrix_one, Matrix.mul_one, Matrix.transpose_permMatrix, permMatrix_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [p, Equiv.swap_apply_def] <;> norm_num
/-- Inequivalence of `qWQH k` and `qGM k` for `3 ≤ k` (line 203). -/
theorem not_areMatrixEquivalent_qWQH_qGM {k : ℕ} (hk : 3 ≤ k) :
    ¬ Matrix.AreMatrixEquivalent (qWQH k) (qGM k) := by
  rintro ⟨p, r, h⟩
  have h00 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR : ((p.permMatrix ℝ)ᵀ * qGM k * r.permMatrix ℝ) ⟨0, by omega⟩ ⟨0, by omega⟩ =
      qGM k (p⁻¹ ⟨0, by omega⟩) (r⁻¹ ⟨0, by omega⟩) := by
    rw [Matrix.transpose_permMatrix, Matrix.mul_apply, Finset.sum_eq_single (r⁻¹ ⟨0, by omega⟩)]
    · rw [permMatrix_mul_apply]; simp [Equiv.Perm.permMatrix]
    · intro b _ hb
      have hne : r b ≠ ⟨0, by omega⟩ := fun heq ↦ hb ((heq ▸ Equiv.symm_apply_apply r b).symm)
      simp [Equiv.Perm.permMatrix, hne]
    · exact fun hb ↦ absurd (Finset.mem_univ _) hb
  rw [show qWQH k ⟨0, by omega⟩ ⟨0, by omega⟩ = ((k : ℝ) - 1) / k by simp, hR, qGM_apply] at h00
  split_ifs at h00 <;> field_simp [hk0] at h00
  · exact absurd (by exact_mod_cast (by linarith : (k : ℝ) = 1) : k = 1) (by omega)
  · exact absurd (by exact_mod_cast (by linarith : (k : ℝ) = 2) : k = 2) (by omega)

/-! ### 2. Unified Householder Characterization, GM Switching, and WQH Switching -/

/-- Householder matrix `I - (1 / k) u uᵀ`. -/
noncomputable def householderMatrix {n : ℕ} (k : ℕ) (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - ((1 : ℝ) / k) • Matrix.of fun i j ↦ u i * u j
@[simp] theorem householderMatrix_apply {n : ℕ} (k : ℕ) (u : Fin n → ℝ) (i j : Fin n) :
    householderMatrix k u i j = (if i = j then (1 : ℝ) else 0) - u i * u j / k := by
  simp [householderMatrix, Matrix.one_apply, div_eq_inv_mul, mul_comm]
theorem householderMatrix_transpose {n : ℕ} (k : ℕ) (u : Fin n → ℝ) :
    (householderMatrix k u)ᵀ = householderMatrix k u := by
  ext i j; simp [eq_comm, mul_comm]
theorem householderMatrix_mem_orthogonalGroup {k : ℕ} (hk : 1 ≤ k) {u : Fin (2 * k) → ℝ}
    (hu : ∀ i, u i = 1 ∨ u i = -1) :
    householderMatrix k u ∈ Matrix.orthogonalGroup (Fin (2 * k)) ℝ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have husq : ∀ i, u i * u i = 1 := fun i ↦ by rcases hu i with h | h <;> rw [h] <;> norm_num
  let U : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ := Matrix.of fun i j ↦ u i * u j
  have hUU : U * U = ((2 * k : ℕ) : ℝ) • U := by
    ext i j; simp only [U, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [show ∑ l : Fin (2 * k), (u i * u l) * (u l * u j) =
        (u i * u j) * ∑ l : Fin (2 * k), (u l * u l) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring]
    simp_rw [husq]; simp [Finset.card_univ, Fintype.card_fin]; ring
  rw [Matrix.mem_orthogonalGroup_iff, householderMatrix_transpose]
  change (1 - ((1 : ℝ) / k) • U) * (1 - ((1 : ℝ) / k) • U) = 1
  simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hUU]
  ext i j; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; field_simp [hk0]; ring
private lemma switchedAdjMatrix_householderMatrix_apply {k : ℕ}
    {u : Fin (2 * k) → ℝ} (Γ : SimpleGraph (Fin (2 * k))) [DecidableRel Γ.Adj]
    (i j : Fin (2 * k)) :
    Matrix.switchedAdjMatrix (householderMatrix k u) Γ i j =
      Γ.adjMatrix ℝ i j - (u i * (Γ.adjMatrix ℝ *ᵥ u) j + u j * (Γ.adjMatrix ℝ *ᵥ u) i) / k +
        (u ⬝ᵥ (Γ.adjMatrix ℝ *ᵥ u)) * (u i * u j) / (k : ℝ) ^ 2 := by
  let A := Γ.adjMatrix ℝ
  let U : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ := Matrix.of fun a b ↦ u a * u b
  have hUA : ∀ a b, (U * A) a b = u a * (A *ᵥ u) b := fun a b ↦ by
    simp only [U, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [show A m b = A b m by simp [A, SimpleGraph.adjMatrix_apply, Γ.adj_comm]]; ring
  have hAU : ∀ a b, (A * U) a b = (A *ᵥ u) a * u b := fun a b ↦ by
    simp only [U, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hUAU : ∀ a b, (U * A * U) a b = (u ⬝ᵥ (A *ᵥ u)) * (u a * u b) := fun a b ↦ by
    simp only [Matrix.mul_apply, hUA, U, Matrix.of_apply, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [Matrix.switchedAdjMatrix_def, householderMatrix_transpose]
  change ((1 - ((1 : ℝ) / k) • U) * A * (1 - ((1 : ℝ) / k) • U)) i j = _
  simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hUA, hAU, hUAU]; dsimp only [A]; ring
private lemma switchedAdjMatrix_householderMatrix_of_const {k : ℕ} (hk : 1 ≤ k)
    {u : Fin (2 * k) → ℝ} (hu : ∀ i, u i = 1 ∨ u i = -1) (Γ : SimpleGraph (Fin (2 * k)))
    [DecidableRel Γ.Adj] {c : ℝ} (hc : ∀ i, u i * (Γ.adjMatrix ℝ *ᵥ u) i = c) :
    Matrix.switchedAdjMatrix (householderMatrix k u) Γ = Γ.adjMatrix ℝ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdot : u ⬝ᵥ (Γ.adjMatrix ℝ *ᵥ u) = 2 * k * c := by
    rw [show u ⬝ᵥ (Γ.adjMatrix ℝ *ᵥ u) = ∑ _i : Fin (2 * k), c from
      Finset.sum_congr rfl fun i _ ↦ hc i]; simp [Finset.card_univ, Fintype.card_fin]
  have hAu : ∀ l, (Γ.adjMatrix ℝ *ᵥ u) l = c * u l := fun l ↦ by
    have husq : u l * u l = 1 := by rcases hu l with h | h <;> rw [h] <;> norm_num
    rw [← mul_one ((Γ.adjMatrix ℝ *ᵥ u) l), ← husq]; linear_combination u l * hc l
  ext i j; rw [switchedAdjMatrix_householderMatrix_apply Γ i j, hdot, hAu i, hAu j]
  field_simp [hk0]; ring
/-- Unified characterization of switching graphs for Householder matrices
`I - (1 / k) u uᵀ` (`u ∈ {±1}^{2k}`, `1 ≤ k`): `Γ` is a switching graph iff
`u_i (A u)_i` is constant across `i`, in which case `Qᵀ A Q = A`. -/
theorem isSwitchingGraph_householderMatrix_iff {k : ℕ} (hk : 1 ≤ k)
    {u : Fin (2 * k) → ℝ} (hu : ∀ i, u i = 1 ∨ u i = -1) (Γ : SimpleGraph (Fin (2 * k)))
    [DecidableRel Γ.Adj] :
    Matrix.IsSwitchingGraph (householderMatrix k u) Γ ↔
      ∃ c : ℝ, ∀ i : Fin (2 * k), u i * (Γ.adjMatrix ℝ *ᵥ u) i = c := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hsw; refine ⟨(u ⬝ᵥ (Γ.adjMatrix ℝ *ᵥ u)) / (2 * k), fun i ↦ ?_⟩
    have husq : u i * u i = 1 := by rcases hu i with h | h <;> rw [h] <;> norm_num
    have hdiag := (hsw.apply_diag i).symm.trans (switchedAdjMatrix_householderMatrix_apply Γ i i)
    rw [show Γ.adjMatrix ℝ i i = 0 by simp [SimpleGraph.adjMatrix_apply], husq] at hdiag
    have hmul := congrArg (· * (k : ℝ) ^ 2) hdiag.symm; field_simp [hk0] at hmul ⊢; linarith
  · rintro ⟨c, hc⟩
    rw [Matrix.isSwitchingGraph_iff, switchedAdjMatrix_householderMatrix_of_const hk hu Γ hc]
    exact SimpleGraph.isAdjMatrix_adjMatrix ℝ Γ
theorem switchedAdjMatrix_householderMatrix_eq {k : ℕ} (hk : 1 ≤ k)
    {u : Fin (2 * k) → ℝ} (hu : ∀ i, u i = 1 ∨ u i = -1) {Γ : SimpleGraph (Fin (2 * k))}
    [DecidableRel Γ.Adj] (hsw : Matrix.IsSwitchingGraph (householderMatrix k u) Γ) :
    Matrix.switchedAdjMatrix (householderMatrix k u) Γ = Γ.adjMatrix ℝ :=
  let ⟨_, hc⟩ := (isSwitchingGraph_householderMatrix_iff hk hu Γ).mp hsw
  switchedAdjMatrix_householderMatrix_of_const hk hu Γ hc
private lemma switch_adj_range_of_householder {W : Type*} [Fintype W] [DecidableEq W]
    {G H : SimpleGraph W} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    {Q : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ} {u : Fin (2 * k) → ℝ}
    (hu : ∀ i, u i = 1 ∨ u i = -1)
    (hQ : Q = householderMatrix k u ∨ Q = -householderMatrix k u)
    {X : Fin (2 * k) ↪ W} (hswQ : Matrix.IsSwitchingGraph Q (G.comap X))
    (hH : ∀ i j, H.Adj (X i) (X j) ↔ G.Adj (X i) (X j)) (i j : Fin (2 * k)) :
    H.Adj (X i) (X j) ↔ (G.qSwitch Q X).Adj (X i) (X j) := by
  have hsw : Matrix.switchedAdjMatrix Q (G.comap X) = (G.comap X).adjMatrix ℝ := by
    rcases hQ with rfl | rfl
    · exact switchedAdjMatrix_householderMatrix_eq hk hu hswQ
    · simpa [Matrix.switchedAdjMatrix_def] using switchedAdjMatrix_householderMatrix_eq hk hu
        (by simpa [Matrix.isSwitchingGraph_iff, Matrix.switchedAdjMatrix_def] using hswQ)
  change _ ↔ ((G.qSwitch Q X).comap X).Adj i j
  rw [SimpleGraph.comap_qSwitch_adj_iff (G := G) (Q := Q) (X := X) i j, hsw, hH i j,
    SimpleGraph.adjMatrix_apply]
  by_cases hadj : G.Adj (X i) (X j) <;> simp [hadj, (G.comap X).ne_of_adj]
private lemma qGM_eq_neg_householder (k : ℕ) : qGM k = -householderMatrix k (fun _ ↦ 1) := by
  ext i j; by_cases hij : i = j <;> simp [qGM_apply, householderMatrix_apply, hij]
private lemma qWQH_eq_householder (k : ℕ) :
    qWQH k = householderMatrix k (fun i : Fin (2 * k) ↦ if i.1 < k then -1 else 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · ext i; exact i.elim0
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    ext i j; rw [qWQH_apply, householderMatrix_apply]
    by_cases hij : i = j
    · subst hij; by_cases hi : i.1 < k <;> simp only [hi, ↓reduceIte] <;> field_simp [hk0]
    · by_cases hi : i.1 < k <;> by_cases hj : j.1 < k <;> simp [hij, hi, hj] <;> ring
/-- `qGM k` is regular orthogonal with row sum `1` for `1 ≤ k`. -/
theorem qGM_isRegularOrthogonal {k : ℕ} (hk : 1 ≤ k) : (qGM k).IsRegularOrthogonal := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, 1, fun i ↦ ?_⟩
  · rw [qGM_eq_neg_householder, Matrix.mem_orthogonalGroup_iff, Matrix.transpose_neg,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact (Matrix.mem_orthogonalGroup_iff _ ℝ).mp
      (householderMatrix_mem_orthogonalGroup hk fun _ ↦ Or.inl rfl)
  · simp_rw [show ∀ j : Fin (2 * k), qGM k i j = (1 : ℝ) / k - if i = j then 1 else 0 from
      fun j ↦ by simp only [qGM_apply]; split_ifs <;> ring]
    rw [Finset.sum_sub_distrib]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [hk0]; ring
/-- `qGM k` is a valid `Q`-switching matrix for `2 ≤ k`. -/
theorem qGM_isQSwitchingMatrix {k : ℕ} (hk : 2 ≤ k) : IsQSwitchingMatrix (qGM k) :=
  (isQSwitchingMatrix_iff _).mpr
    ⟨(qGM_isRegularOrthogonal (by omega)).mem_orthogonalGroup, qGM_hasNoIntegralCols hk⟩
/-- `qWQH k` is regular orthogonal with row sum `1` for `1 ≤ k`. -/
theorem qWQH_isRegularOrthogonal {k : ℕ} (hk : 1 ≤ k) : (qWQH k).IsRegularOrthogonal := by
  let u : Fin (2 * k) → ℝ := fun i ↦ if i.1 < k then -1 else 1
  have husum : ∑ j : Fin (2 * k), u j = 0 := by
    have hs := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
      (p := fun j : Fin (2 * k) ↦ j.1 < k) (f := u)
    have s1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * k) ↦ j.1 < k), u j = -(k : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℝ)) fun j hj ↦ by
        simp [u, (Finset.mem_filter.mp hj).2]]; simp [card_filter_lt k]
    have s2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * k) ↦ ¬ j.1 < k), u j = (k : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun j hj ↦ by
        simp [u, (Finset.mem_filter.mp hj).2], Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_filter_not_lt k
    rw [s1, s2] at hs; linarith
  refine ⟨?_, 1, fun i ↦ ?_⟩
  · rw [qWQH_eq_householder]
    exact householderMatrix_mem_orthogonalGroup hk fun i ↦ by split_ifs <;> simp
  · rw [qWQH_eq_householder]; simp_rw [householderMatrix_apply]
    rw [Finset.sum_sub_distrib]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [show ∑ j : Fin (2 * k), u i * u j / k = (u i / k) * ∑ j : Fin (2 * k), u j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
      husum, mul_zero, sub_zero]
/-- `qWQH k` is a valid `Q`-switching matrix for `2 ≤ k`. -/
theorem qWQH_isQSwitchingMatrix {k : ℕ} (hk : 2 ≤ k) : IsQSwitchingMatrix (qWQH k) :=
  (isQSwitchingMatrix_iff _).mpr
    ⟨(qWQH_isRegularOrthogonal (by omega)).mem_orthogonalGroup, qWQH_hasNoIntegralCols hk⟩
/-- Characterization of `qGM k`-switching graphs: regular graphs on `Fin (2 * k)`. -/
theorem isSwitchingGraph_qGM_iff {k : ℕ} (hk : 1 ≤ k) (Γ : SimpleGraph (Fin (2 * k)))
    [DecidableRel Γ.Adj] :
    Γ ∈ switchingGraphs (qGM k) ↔ ∃ d : ℕ, Γ.IsRegularOfDegree d := by
  rw [mem_switchingGraphs_iff,
    show Matrix.IsSwitchingGraph (qGM k) Γ ↔
        Matrix.IsSwitchingGraph (householderMatrix k (fun _ ↦ 1)) Γ by
      rw [qGM_eq_neg_householder, Matrix.isSwitchingGraph_iff, Matrix.isSwitchingGraph_iff]
      simp [Matrix.switchedAdjMatrix_def],
    isSwitchingGraph_householderMatrix_iff hk fun _ ↦ Or.inl rfl]
  simp_rw [show ∀ i : Fin (2 * k), (1 : ℝ) * (Γ.adjMatrix ℝ *ᵥ (fun _ ↦ 1)) i = (Γ.degree i : ℝ)
    from fun i ↦ by rw [one_mul, Matrix.mulVec, dotProduct]; simp [SimpleGraph.adjMatrix_apply,
      SimpleGraph.degree, SimpleGraph.neighborFinset_def]]
  exact ⟨fun ⟨_, hc⟩ ↦ ⟨Γ.degree ⟨0, by omega⟩,
      fun i ↦ Nat.cast_injective (by rw [hc i, hc ⟨0, by omega⟩])⟩,
    fun ⟨d, hd⟩ ↦ ⟨(d : ℝ), fun i ↦ by rw [hd i]⟩⟩
/-- Combinatorial Godsil–McKay switching condition (`paper_enumeration.tex`, lines 177–184). -/
def IsGMSwitchingSet {W : Type*} (G : SimpleGraph W)
    [DecidableRel G.Adj] (k : ℕ) (X : Fin (2 * k) ↪ W) : Prop :=
  (∃ d : ℕ, (G.comap X).IsRegularOfDegree d) ∧
    ∀ w ∉ Set.range X,
      (Finset.univ.filter fun i : Fin (2 * k) ↦ G.Adj (X i) w).card = 0 ∨
      (Finset.univ.filter fun i : Fin (2 * k) ↦ G.Adj (X i) w).card = k ∨
      (Finset.univ.filter fun i : Fin (2 * k) ↦ G.Adj (X i) w).card = 2 * k
theorem isGMSwitchingSet_def {W : Type*} (G : SimpleGraph W)
    [DecidableRel G.Adj] (k : ℕ) (X : Fin (2 * k) ↪ W) :
    IsGMSwitchingSet G k X =
      ((∃ d : ℕ, (G.comap X).IsRegularOfDegree d) ∧
        ∀ w ∉ Set.range X,
          (Finset.univ.filter fun i : Fin (2 * k) ↦ G.Adj (X i) w).card = 0 ∨
          (Finset.univ.filter fun i : Fin (2 * k) ↦ G.Adj (X i) w).card = k ∨
          (Finset.univ.filter fun i : Fin (2 * k) ↦ G.Adj (X i) w).card = 2 * k) := by rfl
@[simp] theorem isGMSwitchingSet_iff {W : Type*} (G : SimpleGraph W)
    [DecidableRel G.Adj] (k : ℕ) (X : Fin (2 * k) ↪ W) :
    IsGMSwitchingSet G k X ↔
      (∃ d : ℕ, (G.comap X).IsRegularOfDegree d) ∧
        ∀ w ∉ Set.range X,
          (Finset.univ.filter fun i : Fin (2 * k) ↦ G.Adj (X i) w).card = 0 ∨
          (Finset.univ.filter fun i : Fin (2 * k) ↦ G.Adj (X i) w).card = k ∨
          (Finset.univ.filter fun i : Fin (2 * k) ↦ G.Adj (X i) w).card = 2 * k := by rfl
/-- Combinatorial Godsil–McKay switched graph (`paper_enumeration.tex`, lines 183–184). -/
def gmSwitch {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (k : ℕ) (X : Fin (2 * k) ↪ W) : SimpleGraph W where
  Adj u v :=
    if u ∈ Set.range X then
      if v ∈ Set.range X then G.Adj u v
      else if (Finset.univ.filter fun i : Fin (2 * k) ↦ G.Adj (X i) v).card = k then
        ¬ G.Adj u v else G.Adj u v
    else if v ∈ Set.range X then
      if (Finset.univ.filter fun i : Fin (2 * k) ↦ G.Adj (X i) u).card = k then
        ¬ G.Adj u v else G.Adj u v
    else G.Adj u v
  symm := ⟨fun u v huv ↦ by
    split_ifs at huv ⊢ <;> first | exact G.adj_symm huv | exact fun h ↦ huv (G.adj_symm h)⟩
  loopless := ⟨fun u hu ↦ by split_ifs at hu <;> exact G.loopless.irrefl u hu⟩
private lemma qGM_respectingVec_iff {k : ℕ} (hk : 1 ≤ k) {v : Fin (2 * k) → ℝ} :
    Matrix.IsRespectingVec (qGM k) v ↔
      Matrix.IsBinaryVec v ∧
        ((Finset.univ.filter fun i : Fin (2 * k) ↦ v i = 1).card = 0 ∨
         (Finset.univ.filter fun i : Fin (2 * k) ↦ v i = 1).card = k ∨
         (Finset.univ.filter fun i : Fin (2 * k) ↦ v i = 1).card = 2 * k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S := Finset.univ.filter fun i : Fin (2 * k) ↦ v i = 1
  have hsum : ∀ (hv : Matrix.IsBinaryVec v), ∑ i : Fin (2 * k), v i = (S.card : ℝ) := fun hv ↦ by
    rw [Finset.sum_congr rfl (g := fun i ↦ if v i = 1 then (1 : ℝ) else 0) fun i _ ↦ by
      rcases hv i with h | h <;> simp [h], Finset.sum_boole]
  have hQv :
      ∀ j : Fin (2 * k), ((qGM k)ᵀ *ᵥ v) j = (∑ i : Fin (2 * k), v i) / k - v j := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, qGM_apply]
    simp_rw [show ∀ i, (if i = j then (1 : ℝ) / k - 1 else 1 / k) * v i =
      (1 : ℝ) / k * v i - if i = j then v i else 0 from fun i ↦ by split_ifs <;> ring]
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  refine ⟨fun ⟨hv, hQv2⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hs⟩ ↦ ⟨hv, fun j ↦ ?_⟩⟩
  · by_cases hS0 : S.card = 0; · exact Or.inl hS0
    by_cases hS2 : S.card = 2 * k; · exact Or.inr (Or.inr hS2)
    right; left
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ = 0 := by
      have hlt : S.card < (Finset.univ : Finset (Fin (2 * k))).card := by
        have := Finset.card_le_univ S; rw [Finset.card_univ, Fintype.card_fin]
        rw [Fintype.card_fin] at this; omega
      obtain ⟨i₀, _, hiS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨i₀, (hv i₀).resolve_right fun h1 ↦
        hiS ((Finset.mem_filter (p := fun i ↦ v i = 1)).mpr ⟨Finset.mem_univ _, h1⟩)⟩
    have hq := hQv2 i₀; rw [hQv i₀, hsum hv, hi₀, sub_zero] at hq
    rcases hq with h | h
    · exfalso; field_simp [hk0] at h
      exact hS0 (by exact_mod_cast (by linarith : (S.card : ℝ) = 0))
    · exact_mod_cast (by field_simp [hk0] at h; linarith : (S.card : ℝ) = k)
  · rw [hQv j, hsum hv]; rcases hs with hs | hs | hs
    · have h0 : v j = 0 := (hv j).resolve_right fun hj ↦ by
        have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        rw [show S = ∅ from Finset.card_eq_zero.mp hs] at hm; simp at hm
      left; rw [hs, h0]; simp
    · rcases hv j with hj | hj <;> [right; left] <;> (rw [hs, hj]; field_simp [hk0]; ring)
    · have hm : j ∈ S := by
        rw [Finset.eq_univ_of_card S (by simpa [Fintype.card_fin] using hs)]
        exact Finset.mem_univ j
      right; rw [hs, (Finset.mem_filter.mp hm).2]; push_cast; field_simp [hk0]; ring
/-- Theorem 5 (Godsil–McKay switching, lines 177–184): equivalence with `HasQSwitchingTuple`. -/
theorem isGMSwitchingSet_iff_hasQSwitchingTuple {W : Type*}
    (G : SimpleGraph W) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (X : Fin (2 * k) ↪ W) :
    IsGMSwitchingSet G k X ↔ G.HasQSwitchingTuple (qGM k) X := by
  classical
  rw [isGMSwitchingSet_iff, SimpleGraph.hasQSwitchingTuple_iff]
  refine and_congr (by rw [← mem_switchingGraphs_iff, isSwitchingGraph_qGM_iff hk])
    (forall₂_congr fun w _ ↦ ?_)
  rw [qGM_respectingVec_iff hk, show (Finset.univ.filter fun i : Fin (2 * k) ↦
    (if G.Adj (X i) w then (1 : ℝ) else 0) = 1) =
    Finset.univ.filter fun i : Fin (2 * k) ↦ G.Adj (X i) w by ext i; simp,
    and_iff_right (isBinaryVec_adj G X w)]
/-- Theorem 5 (`gmSwitch = qSwitch`, lines 183–184). -/
theorem gmSwitch_eq_qSwitch {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {X : Fin (2 * k) ↪ W}
    (hGM : IsGMSwitchingSet G k X) : gmSwitch G k X = G.qSwitch (qGM k) X := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0' : k ≠ 0 := by omega
  have hGX := (isGMSwitchingSet_iff_hasQSwitchingTuple G hk X).mp hGM
  refine eq_qSwitch_of_cases (fun i j ↦ ?_) (fun i w hw ↦ ?_) (fun u hu v hv ↦ ?_)
  · exact switch_adj_range_of_householder hk (fun _ ↦ Or.inl rfl)
      (Or.inr (qGM_eq_neg_householder k)) hGX.1 (fun _ _ ↦ by simp [gmSwitch]) i j
  · rw [SimpleGraph.qSwitch_adj_tuple_outside G (qGM k) X i hw]
    simp only [gmSwitch, Set.mem_range_self, hw, ↓reduceIte]
    let S := Finset.univ.filter fun j : Fin (2 * k) ↦ G.Adj (X j) w
    have hmul : ((qGM k)ᵀ *ᵥ fun j ↦ if G.Adj (X j) w then (1 : ℝ) else 0) i =
        (S.card : ℝ) / k - if G.Adj (X i) w then 1 else 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, qGM_apply,
        show ∀ j : Fin (2 * k),
          (if j = i then (1 : ℝ) / k - 1 else 1 / k) * (if G.Adj (X j) w then 1 else 0) =
            (if G.Adj (X j) w then 1 else 0) * ((1 : ℝ) / k) -
              (if j = i then if G.Adj (X j) w then 1 else 0 else 0) from fun j ↦ by
          split_ifs <;> ring,
        Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_boole, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]; simp [S, div_eq_mul_inv]
    rw [hmul]; rcases hGM.2 w hw with hc | hc | hc
    · have ha : ¬ G.Adj (X i) w := fun ha ↦ by
        have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha⟩
        rw [show S = ∅ from Finset.card_eq_zero.mp hc] at hm; simp at hm
      simp [S, hc, ha, hk0'.symm]
    · by_cases ha : G.Adj (X i) w <;> simp [S, hc, ha, div_self hk0]
    · have ha : G.Adj (X i) w := (Finset.mem_filter.mp (by
        rw [Finset.eq_univ_of_card S (by simpa [Fintype.card_fin] using hc)]
        exact Finset.mem_univ i : i ∈ S)).2
      simp only [S, hc, show 2 * k ≠ k by omega, ↓reduceIte, ha, true_iff]
      push_cast; field_simp [hk0]; norm_num
  · rw [SimpleGraph.qSwitch_adj_outside G (qGM k) X hu hv]
    simp only [gmSwitch, hu, hv, ↓reduceIte]
/-- Theorem 5: `gmSwitch` preserves `ℝ`-cospectrality and cospectrality. -/
theorem areRCospectral_gmSwitch {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {X : Fin (2 * k) ↪ W}
    (hGM : IsGMSwitchingSet G k X) [DecidableRel (gmSwitch G k X).Adj] :
    G.AreRCospectral (gmSwitch G k X) :=
  areRCospectral_of_eq_qSwitch (qGM_isRegularOrthogonal hk)
    ((isGMSwitchingSet_iff_hasQSwitchingTuple G hk X).mp hGM) (gmSwitch_eq_qSwitch hk hGM)
theorem areCospectral_gmSwitch {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {X : Fin (2 * k) ↪ W}
    (hGM : IsGMSwitchingSet G k X) [DecidableRel (gmSwitch G k X).Adj] :
    G.AreCospectral (gmSwitch G k X) :=
  (areRCospectral_gmSwitch hk hGM).areCospectral

private def wqhDeg0 {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    {k : ℕ} (X : Fin (2 * k) ↪ W) (v : W) : ℕ :=
  (Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k ∧ G.Adj (X j) v).card
private def wqhDeg1 {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    {k : ℕ} (X : Fin (2 * k) ↪ W) (v : W) : ℕ :=
  (Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k ∧ G.Adj (X j) v).card
private lemma wqhDeg_cases {a b k : ℕ} (hk : 1 ≤ k) (hmod : a ≡ b [MOD k])
    (ha : a ≤ k) (hb : b ≤ k) : a = b ∨ (a = 0 ∧ b = k) ∨ (a = k ∧ b = 0) := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod).symm
  have ht3 : t = -1 ∨ t = 0 ∨ t = 1 := by
    rcases le_or_gt t (-2) with h | h
    · exfalso; nlinarith [show (k : ℤ) ≥ 1 by omega]
    · rcases le_or_gt 2 t with h2 | h2
      · exfalso; nlinarith [show (k : ℤ) ≥ 1 by omega]
      · omega
  rcases ht3 with rfl | rfl | rfl <;>
    [exact Or.inr (Or.inl ⟨by omega, by omega⟩); exact Or.inl (by omega);
     exact Or.inr (Or.inr ⟨by omega, by omega⟩)]
private lemma sum_pred_mul_wqhU {k : ℕ} (p : Fin (2 * k) → Prop) [DecidablePred p] :
    ∑ j : Fin (2 * k), (if j.1 < k then (-1 : ℝ) else 1) * (if p j then 1 else 0) =
      ((Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k ∧ p j).card : ℝ) -
        (Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k ∧ p j).card := by
  simp_rw [show ∀ j : Fin (2 * k),
    (if j.1 < k then (-1 : ℝ) else 1) * (if p j then 1 else 0) =
      (if ¬ j.1 < k ∧ p j then (1 : ℝ) else 0) - (if j.1 < k ∧ p j then (1 : ℝ) else 0) from
    fun j ↦ by by_cases hlt : j.1 < k <;> by_cases hp : p j <;> simp [hlt, hp],
    Finset.sum_sub_distrib, Finset.sum_boole]

/-- Characterization of `qWQH k`-switching graphs (`C₀ = {i < k}`, `C₁ = {k ≤ i}`). -/
theorem isSwitchingGraph_qWQH_iff {k : ℕ} (hk : 1 ≤ k) (Γ : SimpleGraph (Fin (2 * k)))
    [DecidableRel Γ.Adj] :
    Γ ∈ switchingGraphs (qWQH k) ↔
      ∃ d : ℤ, ∀ i : Fin (2 * k),
        if i.1 < k then
          ((Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k ∧ Γ.Adj i j).card : ℤ) -
            (Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k ∧ Γ.Adj i j).card = d
        else
          ((Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k ∧ Γ.Adj i j).card : ℤ) -
            (Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k ∧ Γ.Adj i j).card = d := by
  let u : Fin (2 * k) → ℝ := fun i ↦ if i.1 < k then -1 else 1
  rw [mem_switchingGraphs_iff, qWQH_eq_householder, isSwitchingGraph_householderMatrix_iff hk
    fun i ↦ by split_ifs <;> simp]
  let f : Fin (2 * k) → ℤ := fun i ↦
    if i.1 < k then
      ((Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k ∧ Γ.Adj i j).card : ℤ) -
        (Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k ∧ Γ.Adj i j).card
    else
      ((Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k ∧ Γ.Adj i j).card : ℤ) -
        (Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k ∧ Γ.Adj i j).card
  have hid : ∀ i : Fin (2 * k), u i * (Γ.adjMatrix ℝ *ᵥ u) i = -(f i : ℝ) := fun i ↦ by
    rw [show (Γ.adjMatrix ℝ *ᵥ u) i =
        ((Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k ∧ Γ.Adj i j).card : ℝ) -
          (Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k ∧ Γ.Adj i j).card by
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
      simp_rw [mul_comm _ (u _)]; exact sum_pred_mul_wqhU (Γ.Adj i)]
    dsimp only [u, f]
    by_cases hi : i.1 < k <;> simp only [hi, ↓reduceIte, Int.cast_sub, Int.cast_natCast] <;> ring
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨f ⟨0, by omega⟩, fun i ↦ ?_⟩, fun ⟨d, hd⟩ ↦ ⟨-(d : ℝ), fun i ↦ ?_⟩⟩
  · have heq : f i = f ⟨0, by omega⟩ :=
      Int.cast_injective (α := ℝ) (by linarith [hid i, hid ⟨0, by omega⟩, hc i, hc ⟨0, by omega⟩])
    by_cases hi : i.1 < k <;> simpa [f, hi] using heq
  · have hfi : f i = d := by have hi' := hd i; by_cases hi : i.1 < k <;> simpa [f, hi] using hi'
    rw [hid i, hfi]

/-- Combinatorial Wang–Qiu–Hu switching condition (`paper_enumeration.tex`, lines 188–195). -/
def IsWQHSwitchingPair {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (k : ℕ) (X : Fin (2 * k) ↪ W) : Prop :=
  (∃ d : ℤ, ∀ i : Fin (2 * k),
    if i.1 < k then
      ((Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k ∧ G.Adj (X i) (X j)).card : ℤ) -
        (Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k ∧ G.Adj (X i) (X j)).card = d
    else
      ((Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k ∧ G.Adj (X i) (X j)).card : ℤ) -
        (Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k ∧ G.Adj (X i) (X j)).card = d) ∧
  ∀ w ∉ Set.range X, wqhDeg0 G X w ≡ wqhDeg1 G X w [MOD k]
@[simp] theorem isWQHSwitchingPair_iff {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (k : ℕ) (X : Fin (2 * k) ↪ W) :
    IsWQHSwitchingPair G k X ↔
      (∃ d : ℤ, ∀ i : Fin (2 * k),
        if i.1 < k then
          ((Finset.univ.filter fun j : Fin (2 * k) ↦
              ¬ j.1 < k ∧ G.Adj (X i) (X j)).card : ℤ) -
            (Finset.univ.filter fun j : Fin (2 * k) ↦
              j.1 < k ∧ G.Adj (X i) (X j)).card = d
        else
          ((Finset.univ.filter fun j : Fin (2 * k) ↦
              j.1 < k ∧ G.Adj (X i) (X j)).card : ℤ) -
            (Finset.univ.filter fun j : Fin (2 * k) ↦
              ¬ j.1 < k ∧ G.Adj (X i) (X j)).card = d) ∧
      ∀ w ∉ Set.range X,
        (Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k ∧ G.Adj (X j) w).card ≡
          (Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k ∧ G.Adj (X j) w).card [MOD k] :=
  Iff.rfl

/-- Combinatorial Wang–Qiu–Hu switched graph (`paper_enumeration.tex`, lines 194–195). -/
def wqhSwitch {W : Type*} [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (k : ℕ) (X : Fin (2 * k) ↪ W) : SimpleGraph W where
  Adj u v :=
    if u ∈ Set.range X then
      if v ∈ Set.range X then G.Adj u v
      else if (wqhDeg0 G X v = 0 ∧ wqhDeg1 G X v = k) ∨
          (wqhDeg0 G X v = k ∧ wqhDeg1 G X v = 0) then ¬ G.Adj u v else G.Adj u v
    else if v ∈ Set.range X then
      if (wqhDeg0 G X u = 0 ∧ wqhDeg1 G X u = k) ∨
          (wqhDeg0 G X u = k ∧ wqhDeg1 G X u = 0) then ¬ G.Adj u v else G.Adj u v
    else G.Adj u v
  symm := ⟨fun u v huv ↦ by
    split_ifs at huv ⊢ <;> first | exact G.adj_symm huv | exact fun h ↦ huv (G.adj_symm h)⟩
  loopless := ⟨fun u hu ↦ by split_ifs at hu <;> exact G.loopless.irrefl u hu⟩
private lemma wqhDeg_extremes {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    {k : ℕ} (X : Fin (2 * k) ↪ W) (w : W) :
    wqhDeg0 G X w ≤ k ∧ wqhDeg1 G X w ≤ k ∧
    (wqhDeg0 G X w = 0 → ∀ i : Fin (2 * k), i.1 < k → ¬ G.Adj (X i) w) ∧
    (wqhDeg0 G X w = k → ∀ i : Fin (2 * k), i.1 < k → G.Adj (X i) w) ∧
    (wqhDeg1 G X w = 0 → ∀ i : Fin (2 * k), ¬ i.1 < k → ¬ G.Adj (X i) w) ∧
    (wqhDeg1 G X w = k → ∀ i : Fin (2 * k), ¬ i.1 < k → G.Adj (X i) w) := by
  let A0 := Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k
  let A1 := Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k
  let B0 := Finset.univ.filter fun j : Fin (2 * k) ↦ j.1 < k ∧ G.Adj (X j) w
  let B1 := Finset.univ.filter fun j : Fin (2 * k) ↦ ¬ j.1 < k ∧ G.Adj (X j) w
  have hB0 : B0 ⊆ A0 := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
  have hB1 : B1 ⊆ A1 := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
  refine ⟨(Finset.card_le_card hB0).trans (card_filter_lt k).le,
    (Finset.card_le_card hB1).trans (card_filter_not_lt k).le, ?_, ?_, ?_, ?_⟩
  · intro h0 i hi hadj; have hm : i ∈ B0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, hadj⟩
    rw [show B0 = ∅ from Finset.card_eq_zero.mp h0] at hm; simp at hm
  · intro hk i hi
    have heq := Finset.eq_of_subset_of_card_le hB0 (by rw [card_filter_lt k]; exact hk.symm.le)
    exact (Finset.mem_filter.mp (by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      : i ∈ B0)).2.2
  · intro h0 i hi hadj; have hm : i ∈ B1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, hadj⟩
    rw [show B1 = ∅ from Finset.card_eq_zero.mp h0] at hm; simp at hm
  · intro hk i hi
    have heq :=
      Finset.eq_of_subset_of_card_le hB1 (by rw [card_filter_not_lt k]; exact hk.symm.le)
    exact (Finset.mem_filter.mp (by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      : i ∈ B1)).2.2
private lemma qWQH_mulVec_outside {W : Type*} (G : SimpleGraph W)
    [DecidableRel G.Adj] {k : ℕ} (X : Fin (2 * k) ↪ W) (w : W) (i : Fin (2 * k)) :
    ((qWQH k)ᵀ *ᵥ fun j ↦ if G.Adj (X j) w then (1 : ℝ) else 0) i =
      (if G.Adj (X i) w then (1 : ℝ) else 0) +
        (if i.1 < k then ((wqhDeg1 G X w : ℝ) - (wqhDeg0 G X w : ℝ)) / k
         else ((wqhDeg0 G X w : ℝ) - (wqhDeg1 G X w : ℝ)) / k) := by
  let v : Fin (2 * k) → ℝ := fun j ↦ if G.Adj (X j) w then 1 else 0
  let u : Fin (2 * k) → ℝ := fun j ↦ if j.1 < k then -1 else 1
  let U : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ := Matrix.of fun a b ↦ u a * u b
  rw [qWQH_transpose, qWQH_eq_householder]
  have hmul : (householderMatrix k u *ᵥ v) i = v i - u i * (u ⬝ᵥ v) / k := by
    change ((1 - ((1 : ℝ) / k) • U) *ᵥ v) i = _
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [show (U *ᵥ v) i = u i * (u ⬝ᵥ v) by
      simp only [U, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]]
    ring
  rw [hmul, show u ⬝ᵥ v = (wqhDeg1 G X w : ℝ) - (wqhDeg0 G X w : ℝ) by
    simpa [dotProduct, u, v, wqhDeg1, wqhDeg0] using sum_pred_mul_wqhU (fun j ↦ G.Adj (X j) w)]
  dsimp [u, v]; by_cases hi : i.1 < k <;> simp [hi] <;> ring
private lemma wqh_modEq_iff_respectingVec {W : Type*} (G : SimpleGraph W)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (X : Fin (2 * k) ↪ W) (w : W) :
    wqhDeg0 G X w ≡ wqhDeg1 G X w [MOD k] ↔
      Matrix.IsRespectingVec (qWQH k) (fun j ↦ if G.Adj (X j) w then 1 else 0) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Matrix.isRespectingVec_iff, and_iff_right (isBinaryVec_adj G X w), Matrix.isBinaryVec_iff]
  simp_rw [qWQH_mulVec_outside G X w]
  obtain ⟨hd0, hd1, h0z, h0k, h1z, h1k⟩ := wqhDeg_extremes G X w
  set d0 := wqhDeg0 G X w; set d1 := wqhDeg1 G X w; constructor
  · intro hmod i; rcases wqhDeg_cases hk hmod hd0 hd1 with h | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · by_cases hi : i.1 < k <;> by_cases ha : G.Adj (X i) w <;> simp [hi, ha, h]
    · by_cases hi : i.1 < k <;> [simp [hi, h0z h0 i hi, h0, h1, div_self hk0];
        simp [hi, h1k h1 i hi, h0, h1, neg_div, div_self hk0]]
    · by_cases hi : i.1 < k <;> [simp [hi, h0k h0 i hi, h0, h1, neg_div, div_self hk0];
        simp [hi, h1z h1 i hi, h0, h1, div_self hk0]]
  · intro hres; have h0 := hres ⟨0, by omega⟩
    simp only [show (⟨0, by omega⟩ : Fin (2 * k)).1 < k by simp; omega, ↓reduceIte] at h0
    have hlin : ∀ z : ℤ, ((d1 : ℝ) - d0) / k = z → (d1 : ℤ) - d0 = k * z := fun z hz ↦
      Int.cast_injective (α := ℝ) (by push_cast; field_simp [hk0] at hz; linarith)
    by_cases ha : G.Adj (X ⟨0, by omega⟩) w <;> simp only [ha, ↓reduceIte] at h0 <;>
      rcases h0 with h | h
    · have : (d1 : ℤ) - d0 = -k := by have := hlin (-1) (by push_cast; linarith); linarith
      have hd : d0 = k ∧ d1 = 0 := by omega
      rw [hd.1, hd.2]; exact Nat.modEq_zero_iff_dvd.mpr ⟨1, by ring⟩
    · rw [show d0 = d1 by have := hlin 0 (by push_cast; linarith); omega]
    · rw [show d0 = d1 by have := hlin 0 (by push_cast; linarith); omega]
    · have : (d1 : ℤ) - d0 = k := by have := hlin 1 (by push_cast; linarith); linarith
      have hd : d0 = 0 ∧ d1 = k := by omega
      rw [hd.1, hd.2]; exact (Nat.modEq_zero_iff_dvd.mpr ⟨1, by ring⟩).symm
/-- Theorem 6 (Wang–Qiu–Hu switching, lines 188–195): equivalence with `HasQSwitchingTuple`. -/
theorem isWQHSwitchingPair_iff_hasQSwitchingTuple {W : Type*}
    (G : SimpleGraph W) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (X : Fin (2 * k) ↪ W) :
    IsWQHSwitchingPair G k X ↔ G.HasQSwitchingTuple (qWQH k) X := by
  classical
  rw [isWQHSwitchingPair_iff, SimpleGraph.hasQSwitchingTuple_iff]
  refine and_congr ?_ (forall₂_congr fun w _ ↦ wqh_modEq_iff_respectingVec G hk X w)
  rw [← mem_switchingGraphs_iff, isSwitchingGraph_qWQH_iff hk]; rfl
/-- Theorem 6 (`wqhSwitch = qSwitch`, lines 194–195). -/
theorem wqhSwitch_eq_qSwitch {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {X : Fin (2 * k) ↪ W}
    (hWQH : IsWQHSwitchingPair G k X) : wqhSwitch G k X = G.qSwitch (qWQH k) X := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0' : k ≠ 0 := by omega
  have hGX := (isWQHSwitchingPair_iff_hasQSwitchingTuple G hk X).mp hWQH
  refine eq_qSwitch_of_cases (fun i j ↦ ?_) (fun i w hw ↦ ?_) (fun u' hu' v' hv' ↦ ?_)
  · exact switch_adj_range_of_householder hk (fun _ ↦ by split_ifs <;> simp)
      (Or.inl (qWQH_eq_householder k)) hGX.1 (fun _ _ ↦ by simp [wqhSwitch]) i j
  · rw [SimpleGraph.qSwitch_adj_tuple_outside G (qWQH k) X i hw, qWQH_mulVec_outside G X w i]
    simp only [wqhSwitch, Set.mem_range_self, hw, ↓reduceIte]
    obtain ⟨hd0, hd1, h0z, h0k, h1z, h1k⟩ := wqhDeg_extremes G X w
    rcases wqhDeg_cases hk (hWQH.2 w hw) hd0 hd1 with heq | h0 | h0
    · simp only [show ¬ ((wqhDeg0 G X w = 0 ∧ wqhDeg1 G X w = k) ∨
        (wqhDeg0 G X w = k ∧ wqhDeg1 G X w = 0)) by omega, ↓reduceIte]
      by_cases hi : i.1 < k <;> by_cases ha : G.Adj (X i) w <;> simp [hi, ha, heq]
    · by_cases hi : i.1 < k <;>
        [simp [h0, hi, h0z h0.1 i hi, hk0'.symm, div_self hk0];
         simp [h0, hi, h1k h0.2 i hi, hk0'.symm, neg_div, div_self hk0]]
    · by_cases hi : i.1 < k <;>
        [simp [h0, hi, h0k h0.1 i hi, hk0'.symm, neg_div, div_self hk0];
         simp [h0, hi, h1z h0.2 i hi, hk0'.symm, div_self hk0]]
  · rw [SimpleGraph.qSwitch_adj_outside G (qWQH k) X hu' hv']
    simp only [wqhSwitch, hu', hv', ↓reduceIte]
/-- Theorem 6: `wqhSwitch` preserves `ℝ`-cospectrality and cospectrality. -/
theorem areRCospectral_wqhSwitch {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {X : Fin (2 * k) ↪ W}
    (hWQH : IsWQHSwitchingPair G k X) [DecidableRel (wqhSwitch G k X).Adj] :
    G.AreRCospectral (wqhSwitch G k X) :=
  areRCospectral_of_eq_qSwitch (qWQH_isRegularOrthogonal hk)
    ((isWQHSwitchingPair_iff_hasQSwitchingTuple G hk X).mp hWQH) (wqhSwitch_eq_qSwitch hk hWQH)
theorem areCospectral_wqhSwitch {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) {X : Fin (2 * k) ↪ W}
    (hWQH : IsWQHSwitchingPair G k X) [DecidableRel (wqhSwitch G k X).Adj] :
    G.AreCospectral (wqhSwitch G k X) :=
  (areRCospectral_wqhSwitch hk hWQH).areCospectral

end Papers.arxiv_2503_08627
