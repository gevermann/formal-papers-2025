module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengming Xu, Mengmeng LI, "Multilevel
   constructions of constant dimension codes based on one-factorization of complete graphs",
   arXiv:2510.27071 (v1), https://arxiv.org/abs/2510.27071v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27071.BlockFDRMC
public import Papers.arxiv_2510_27071.SmallFDRMC

import Mathlib.Tactic.FinCases

/-!
# Cardinality of Component $\mathscr{B}$ (Section 3.2.1)

This module formalizes Section 3.2.1 (lines 496–688) of Xu and Li (`arXiv:2510.27071v1`):
1. `dimB`: constructed FDRMC dimension exponents $d_{i, j}$ for $0 \le i < j < n$
   (`1 ≤ i < j ≤ n` in 1-indexed paper coordinates).
2. `exists_isFDRMC_residualDiagramB` and `exists_isFDRMC_residualDiagramOfVecB`: existence of an
   $[\mathcal{F}_{i, j}, d_{i, j}, 2t]_q$ FDRMC in every case (`1 ≤ i ≤ n - 4`, `i = n - 1`,
   `i = n - 2`, `i = n - 3`, including $n = 5, t = 2$; $n = 5, t \ne 2, q \ge 4$; and
   $n = 5, t \ne 2, q < 4$).
3. `cardBFormula` and `ncard_codeB_eq`: exact closed-form formula for $|\mathscr{B}|$ across all
   4 parameter regimes (`n ≥ 6`, `n = 5, t = 2`, `n = 5, t ≠ 2, q ≥ 4`, `n = 5, t ≠ 2, q < 4`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_27071

/-! ### 1. Exact $v_{\min}$ and Auxiliary Index Lemmas for $\mathcal{F}_{i,j}$ -/

private lemma card_filter_lt_local {a b : ℕ} (h : a ≤ b) :
    (Finset.univ.filter (fun j : Fin b ↦ j.val < a)).card = a := by
  have heq : Finset.univ.filter (fun j : Fin b ↦ j.val < a) = (Finset.univ : Finset (Fin a)).map
      ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt h⟩,
        fun _ _ hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)⟩ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_Ico_local {n a b : ℕ} (ha : a ≤ b) (hb : b ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ a ≤ j.val ∧ j.val < b)).card = b - a := by
  refine (Finset.card_bij (fun j _ ↦ j.val - a) ?_ ?_ ?_).trans (Finset.card_range (b - a))
  · intro j hj; rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ h
    have := (Finset.mem_filter.mp hj₁).2.1; have := (Finset.mem_filter.mp hj₂).2.1
    exact Fin.ext (by omega)
  · intro r hr; have := Finset.mem_range.mp hr
    exact ⟨⟨a + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega,
      by dsimp; omega⟩, by dsimp; omega⟩

private lemma rowWidth_eq_local {m n : ℕ} (D : RectFerrersDiagram m n) (i : Fin m) :
    D.rowWidth i = (Finset.univ.filter (fun j : Fin n ↦ i.val < D.colHeight j)).card := rfl

private lemma colHeight_residualDiagramB_local (n t : ℕ) (i j : Fin n) (c : Fin (n * t - 2 * t)) :
    (residualDiagramB n t i j).colHeight c =
      if c.val < i.val * t then t else if c.val < (j.val - 1) * t then 2 * t else 3 * t := rfl

private lemma colHeight_combineDiagram_local {m₁ n₁ m₂ n₂ : ℕ} (D₁ : RectFerrersDiagram m₁ n₁)
    (D₂ : RectFerrersDiagram m₂ n₂) (m₃ n₃ : ℕ) (hm₃ : m₁ ≤ m₃) (hn₃ : n₂ ≤ n₃)
    (j : Fin (n₁ + n₃)) :
    (combineDiagram D₁ D₂ m₃ n₃ hm₃ hn₃).colHeight j =
      if hj₁ : j.val < n₁ then D₁.colHeight ⟨j.val, hj₁⟩
      else if _ : j.val < n₁ + (n₃ - n₂) then m₃
      else m₃ + D₂.colHeight ⟨j.val - (n₁ + (n₃ - n₂)), by have := j.isLt; omega⟩ := rfl

private lemma colHeight_blockMultiplesDiagram_local {p : ℕ} (hp : 1 ≤ p) (μ k : Fin p → ℕ)
    (hk_mono : StrictMono k) (j : Fin (∑ s : Fin p, μ s)) :
    (blockMultiplesDiagram hp μ k hk_mono).colHeight j =
      k (finSigmaFinEquiv.symm j).1 * Finset.univ.sup μ := rfl

private lemma mem_codeB_iff_local {F : Type*} [Field F] {n t s : ℕ}
    (P : Fin s → Finset (Fin n → Fin 2)) (M : Fin s → Matrix (Fin t) (Fin (2 * t)) F)
    (D_B : (Fin n → Fin 2) → Set (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F))
    (U : Submodule F (Fin ((n + 3) * t) → F)) :
    U ∈ codeB t P M D_B ↔ ∃ i : Fin s, ∃ v ∈ P i,
      U ∈ echelonLiftedCode (idVecB n t v)
        (combineQuasiPendingMatrix (w := idVecB n t v) (M i) '' D_B v) := by
  change U ∈ ⋃ (i : Fin s) (v ∈ P i), echelonLiftedCode (idVecB n t v)
    (combineQuasiPendingMatrix (w := idVecB n t v) (M i) '' D_B v) ↔ _
  simp only [Set.mem_iUnion, exists_prop]

private lemma echelonLiftedCode_eq_image_local {F : Type*} [Field F] {n : ℕ}
    (v : Fin n → Fin 2) (S : Set (Matrix (Fin (binWeight v)) (Fin (n - binWeight v)) F)) :
    echelonLiftedCode v S = echelonLift v '' S := rfl

private lemma isFDRMC_iff_local {F : Type*} [Field F] {m n k δ : ℕ}
    {D : RectFerrersDiagram m n} {C : Submodule F (Matrix (Fin m) (Fin n) F)} :
    IsFDRMC F D k δ C ↔
      C ≤ D.matrixSpace F ∧ Module.finrank F C = k ∧ ∀ A ∈ C, A ≠ 0 → δ ≤ A.rank :=
  Iff.rfl

private lemma rank_eq_of_shift_cols_B {F : Type*} [Field F] {r₁ c₁ c₂ : ℕ} (k : ℕ)
    (hk : k + c₂ = c₁) (M₁ : Matrix (Fin r₁) (Fin c₁) F) (M₂ : Matrix (Fin r₁) (Fin c₂) F)
    (h0 : ∀ r (c : Fin c₁), c.val < k → M₁ r c = 0)
    (hshift : ∀ r (c : Fin c₂), M₁ r ⟨k + c.val, by omega⟩ = M₂ r c) : M₁.rank = M₂.rank := by
  have hrk {r c : ℕ} (M : Matrix (Fin r) (Fin c) F) :
      M.rank = Module.finrank F (LinearMap.range M.vecMulLinear) := by
    rw [← Matrix.rank_transpose]; change Module.finrank F (LinearMap.range Mᵀ.mulVecLin) = _
    rw [Matrix.mulVecLin_transpose]
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker M₁.vecMulLinear
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker M₂.vecMulLinear
  rw [← hrk] at hrn₁ hrn₂
  have hker : LinearMap.ker M₁.vecMulLinear = LinearMap.ker M₂.vecMulLinear := by
    ext u; rw [LinearMap.mem_ker, LinearMap.mem_ker]; change u ᵥ* M₁ = 0 ↔ u ᵥ* M₂ = 0
    refine ⟨fun h ↦ funext fun c ↦ by
      simpa [Matrix.vecMul, dotProduct, hshift] using congr_fun h ⟨k + c.val, by omega⟩,
      fun h ↦ funext fun c ↦ ?_⟩
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    by_cases hc : c.val < k
    · exact Finset.sum_eq_zero fun r _ ↦ by simp [h0 r c hc]
    · rw [show (∑ r : Fin r₁, u r * M₁ r c) = (u ᵥ* M₂) ⟨c.val - k, by omega⟩ by
        simp only [Matrix.vecMul, dotProduct, ← hshift]
        exact Finset.sum_congr rfl fun r _ ↦ by congr 2; ext; dsimp; omega, h, Pi.zero_apply]
  rw [hker] at hrn₁; omega

private lemma rank_eq_of_prefix_cols_B {F : Type*} [Field F] {r₁ c₁ c₂ : ℕ}
    (hc : c₂ ≤ c₁) (M₁ : Matrix (Fin r₁) (Fin c₁) F) (M₂ : Matrix (Fin r₁) (Fin c₂) F)
    (hpref : ∀ r (c : Fin c₂), M₁ r ⟨c.val, lt_of_lt_of_le c.isLt hc⟩ = M₂ r c)
    (h0 : ∀ r (c : Fin c₁), c₂ ≤ c.val → M₁ r c = 0) : M₁.rank = M₂.rank := by
  have hrk {r c : ℕ} (M : Matrix (Fin r) (Fin c) F) :
      M.rank = Module.finrank F (LinearMap.range M.vecMulLinear) := by
    rw [← Matrix.rank_transpose]; change Module.finrank F (LinearMap.range Mᵀ.mulVecLin) = _
    rw [Matrix.mulVecLin_transpose]
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker M₁.vecMulLinear
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker M₂.vecMulLinear
  rw [← hrk] at hrn₁ hrn₂
  have hker : LinearMap.ker M₁.vecMulLinear = LinearMap.ker M₂.vecMulLinear := by
    ext u; rw [LinearMap.mem_ker, LinearMap.mem_ker]; change u ᵥ* M₁ = 0 ↔ u ᵥ* M₂ = 0
    refine ⟨fun h ↦ funext fun c ↦ by
      simpa [Matrix.vecMul, dotProduct, hpref] using
        congr_fun h ⟨c.val, lt_of_lt_of_le c.isLt hc⟩,
      fun h ↦ funext fun c ↦ ?_⟩
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    by_cases hlt : c.val < c₂
    · exact (show (∑ r : Fin r₁, u r * M₁ r c) = (u ᵥ* M₂) ⟨c.val, hlt⟩ from
        Finset.sum_congr rfl fun r _ ↦ by
          have := hpref r ⟨c.val, hlt⟩; exact congrArg (u r * ·) this).trans
        (congr_fun h ⟨c.val, hlt⟩)
    · exact Finset.sum_eq_zero fun r _ ↦ by simp [h0 r c (not_lt.mp hlt)]
  rw [hker] at hrn₁; omega

private lemma finrank_map_of_inj_B {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (f : V →ₗ[F] W) (hf : Function.Injective f) (S : Submodule F V) :
    Module.finrank F (S.map f) = Module.finrank F S := by
  let g : S →ₗ[F] S.map f :=
    { toFun := fun x ↦ ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun c x ↦ by ext; simp }
  have hbij : Function.Bijective g :=
    ⟨fun x y h ↦ Subtype.ext (hf (congrArg Subtype.val h)),
     fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  exact (LinearEquiv.ofBijective g hbij).finrank_eq.symm

/-- The constructed dimension exponent `dimB n t q i j` (0-indexed $i < j < n$) of the FDRMC for
$\mathcal{F}_{i,j}$ in Section 3.2.1. -/
@[expose] def dimB (n t q i j : ℕ) : ℕ :=
  if i + 4 ≤ n - 1 then (n - i - 2) * t + (n - 1 - j) * t ^ 2
  else if i = n - 2 then 0
  else if i = n - 3 then if j = n - 2 then 2 * t else t
  else
    if j = n - 3 then (if 6 ≤ n then 2 * t ^ 2 + 2 * t else t ^ 2 + 3 * t)
    else if j = n - 2 then
      (if 6 ≤ n ∨ t = 2 ∨ 4 ≤ q then t ^ 2 + 2 * t else 3 * t)
    else 2 * t

private lemma dropLeftCols_isFDRMC {F : Type*} [Field F] {m n k δ : ℕ}
    (D : RectFerrersDiagram m n) (d : ℕ) (hd : d ≤ n)
    (hC : ∃ C, IsFDRMC F (D.dropLeftCols d) k δ C) :
    ∃ C, IsFDRMC F D k δ C := by
  rcases hC with ⟨C, hC⟩; rw [isFDRMC_iff_local] at hC
  let φ : Matrix (Fin m) (Fin (n - d)) F →ₗ[F] Matrix (Fin m) (Fin n) F :=
    { toFun := fun A i j ↦ if hj : d ≤ j.val then A i ⟨j.val - d, by have := j.isLt; omega⟩ else 0
      map_add' := fun A B ↦ by
        ext i j; change (if hj : d ≤ j.val then (A + B) _ _ else 0) =
          (if hj : d ≤ j.val then A _ _ else 0) + (if hj : d ≤ j.val then B _ _ else 0)
        by_cases hj : d ≤ j.val <;> simp [hj]
      map_smul' := fun c A ↦ by
        ext i j; change (if hj : d ≤ j.val then (c • A) _ _ else 0) =
          c • (if hj : d ≤ j.val then A _ _ else 0)
        by_cases hj : d ≤ j.val <;> simp [hj] }
  have hφ_apply (A : Matrix (Fin m) (Fin (n - d)) F) (i : Fin m) (j : Fin n) :
      φ A i j = if hj : d ≤ j.val then A i ⟨j.val - d, by have := j.isLt; omega⟩ else 0 := rfl
  have hφ_inj : Function.Injective φ := by
    intro A B h; ext i j
    have hv := congr_fun (congr_fun h i) ⟨d + j.val, by have := j.isLt; omega⟩
    rw [hφ_apply, hφ_apply] at hv
    simpa [Nat.le_add_right d j.val] using hv
  have hφ_rank (A : Matrix (Fin m) (Fin (n - d)) F) : (φ A).rank = A.rank := by
    have hr := rank_eq_of_shift_cols_B d (by omega : d + (n - d) = n) (φ A) A
      (fun i j hj ↦ by rw [hφ_apply]; simp [not_le.mpr hj])
      (fun i j ↦ by rw [hφ_apply]; simp [Nat.le_add_right d j.val])
    exact hr
  refine ⟨C.map φ, ?_⟩
  rw [isFDRMC_iff_local]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩ i j hij; rw [hφ_apply]
    split_ifs with hj
    · refine hC.1 hA i ⟨j.val - d, by have := j.isLt; omega⟩ ?_
      rw [RectFerrersDiagram.colHeight_dropLeftCols]
      have hjeq : (⟨d + (j.val - d), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      rwa [hjeq]
    · rfl
  · rw [finrank_map_of_inj_B φ hφ_inj, hC.2.1]
  · rintro _ ⟨A, hA, rfl⟩ hne
    rw [hφ_rank]; exact hC.2.2 A hA fun h0 ↦ hne (by simp [h0])

private lemma castDim_isFDRMC {F : Type*} [Field F] {m₁ m₂ n₁ n₂ k δ : ℕ}
    {D₁ : RectFerrersDiagram m₁ n₁} {D₂ : RectFerrersDiagram m₂ n₂}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (hD : D₁.castDim hm hn = D₂)
    (hC : ∃ C, IsFDRMC F D₁ k δ C) : ∃ C, IsFDRMC F D₂ k δ C := by
  subst hm; subst hn; subst hD
  rcases hC with ⟨C, hC⟩; rw [isFDRMC_iff_local] at hC
  refine ⟨C, ?_⟩
  rw [isFDRMC_iff_local]
  refine ⟨?_, hC.2.1, hC.2.2⟩
  rintro A hA i j hij; exact hC.1 hA i j (by simpa using hij)

private lemma exists_isFDRMC_residualDiagramB_case1 (F : Type*) [Field F] [Finite F]
    {n t : ℕ} (_ht : Even t) (ht2 : 2 ≤ t) (_hn : 5 ≤ n) {i j : Fin n} (hij : i < j)
    (hi : i.val + 4 ≤ n - 1) :
    ∃ C, IsFDRMC F (residualDiagramB n t i j) ((n - i.val - 2) * t + (n - 1 - j.val) * t ^ 2)
      (2 * t) C := by
  let d := i.val * t
  have hi5 : i.val + 5 ≤ n := by omega
  have hnt : d ≤ n * t - 2 * t := by
    have hmul : (i.val + 5) * t ≤ n * t := Nat.mul_le_mul_right t hi5
    have hadd : i.val * t + 5 * t ≤ n * t := by simpa [Nat.add_mul] using hmul
    change i.val * t ≤ n * t - 2 * t; omega
  refine dropLeftCols_isFDRMC (residualDiagramB n t i j) d hnt ?_
  let D' := ((residualDiagramB n t i j).dropLeftCols d).transpose
  have hmn : 3 * t ≤ n * t - 2 * t - d := by
    have hmul : (i.val + 5) * t ≤ n * t := Nat.mul_le_mul_right t hi5
    have hadd : i.val * t + 5 * t ≤ n * t := by simpa [Nat.add_mul] using hmul
    change 3 * t ≤ n * t - 2 * t - i.val * t; omega
  have hδ : 1 ≤ 2 * t := by omega
  have hδn : 2 * t ≤ 3 * t := by omega
  have hcol : ∀ r : Fin (3 * t), 3 * t - (2 * t - 1) ≤ r.val →
      3 * t ≤ D'.colHeight r := by
    intro r hr
    change 3 * t ≤ ((residualDiagramB n t i j).dropLeftCols d).transpose.colHeight r
    rw [RectFerrersDiagram.colHeight_transpose, rowWidth_eq_local]
    have hrr : r.rev.val < 2 * t := by rw [Fin.val_rev]; omega
    have hall : Finset.univ.filter (fun c : Fin (n * t - 2 * t - d) ↦
        r.rev.val < ((residualDiagramB n t i j).dropLeftCols d).colHeight c) = Finset.univ := by
      rw [Finset.filter_eq_self]; intro c _
      rw [RectFerrersDiagram.colHeight_dropLeftCols, colHeight_residualDiagramB_local]
      have hnot : ¬ (d + c.val < i.val * t) := by dsimp [d]; omega
      simp only [hnot, ↓reduceIte]; split_ifs <;> omega
    rw [hall, Finset.card_univ, Fintype.card_fin]; exact hmn
  obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D' hmn hδ hδn hcol
  have hsum : (∑ r ∈ Finset.univ.filter (fun r : Fin (3 * t) ↦ r.val < 3 * t - (2 * t - 1)),
      D'.colHeight r) = (n - i.val - 2) * t + (n - 1 - j.val) * t ^ 2 := by
    have hD'_val (r : Fin (3 * t)) (hr : r.val < t + 1) :
        D'.colHeight r = if r.val < t then (n - 1 - j.val) * t else n * t - 2 * t - d := by
      change ((residualDiagramB n t i j).dropLeftCols d).transpose.colHeight r = _
      rw [RectFerrersDiagram.colHeight_transpose, rowWidth_eq_local]
      by_cases hrt : r.val < t
      · simp only [hrt, ↓reduceIte]
        have hrr : 2 * t ≤ r.rev.val := by rw [Fin.val_rev]; omega
        have hfilt : Finset.univ.filter (fun c : Fin (n * t - 2 * t - d) ↦
            r.rev.val < ((residualDiagramB n t i j).dropLeftCols d).colHeight c) =
            Finset.univ.filter (fun c : Fin (n * t - 2 * t - d) ↦
              (j.val - 1) * t - d ≤ c.val) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            RectFerrersDiagram.colHeight_dropLeftCols, colHeight_residualDiagramB_local]
          have hnot : ¬ (d + c.val < i.val * t) := by dsimp [d]; omega
          simp only [hnot, ↓reduceIte]; split_ifs with hlt <;> omega
        rw [hfilt]
        have hle1 : (j.val - 1) * t - d ≤ n * t - 2 * t - d := by
          have hj1 : j.val - 1 ≤ n - 2 := by have := j.isLt; omega
          have hmul : (j.val - 1 + 2) * t ≤ n * t := Nat.mul_le_mul_right t (by omega)
          have hadd : (j.val - 1) * t + 2 * t ≤ n * t := by simpa [Nat.add_mul] using hmul
          omega
        have hcard := card_filter_Ico_local hle1 le_rfl
        have hsub : (n * t - 2 * t - d) - ((j.val - 1) * t - d) = (n - 1 - j.val) * t := by
          have hij' : i.val < j.val := hij
          have hj_lt : j.val < n := j.isLt
          have hd_le : d ≤ (j.val - 1) * t := Nat.mul_le_mul_right t (by omega)
          have hjt_le : (j.val - 1) * t ≤ n * t - 2 * t := by
            have hmul : (j.val - 1 + 2) * t ≤ n * t := Nat.mul_le_mul_right t (by omega)
            have hadd : (j.val - 1) * t + 2 * t ≤ n * t := by simpa [Nat.add_mul] using hmul
            omega
          calc (n * t - 2 * t - d) - ((j.val - 1) * t - d)
              = n * t - 2 * t - (j.val - 1) * t := Nat.sub_sub_sub_cancel_right hd_le
            _ = (n - 2) * t - (j.val - 1) * t := by rw [← Nat.sub_mul n 2 t]
            _ = (n - 2 - (j.val - 1)) * t := by rw [← Nat.sub_mul (n - 2) (j.val - 1) t]
            _ = (n - 1 - j.val) * t := by rw [show n - 2 - (j.val - 1) = n - 1 - j.val by omega]
        rw [← hsub]; convert hcard using 2; ext c; simp
      · simp only [hrt, ↓reduceIte]
        have hr_eq : r.val = t := by omega
        have hrr : r.rev.val = 2 * t - 1 := by rw [Fin.val_rev, hr_eq]; omega
        have hall : Finset.univ.filter (fun c : Fin (n * t - 2 * t - d) ↦
            r.rev.val < ((residualDiagramB n t i j).dropLeftCols d).colHeight c) = Finset.univ := by
          rw [Finset.filter_eq_self]; intro c _
          rw [RectFerrersDiagram.colHeight_dropLeftCols, colHeight_residualDiagramB_local]
          have hnot : ¬ (d + c.val < i.val * t) := by dsimp [d]; omega
          simp only [hnot, ↓reduceIte]; split_ifs <;> omega
        rw [hall, Finset.card_univ, Fintype.card_fin]
    have hsplit : Finset.univ.filter (fun r : Fin (3 * t) ↦ r.val < 3 * t - (2 * t - 1)) =
        insert ⟨t, by omega⟩ (Finset.univ.filter (fun r : Fin (3 * t) ↦ r.val < t)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp), hD'_val ⟨t, by omega⟩ (by dsimp; omega)]
    simp only [lt_irrefl, ↓reduceIte]
    have hsum_lt : ∑ r ∈ Finset.univ.filter (fun r : Fin (3 * t) ↦ r.val < t), D'.colHeight r =
        t * ((n - 1 - j.val) * t) := by
      rw [Finset.sum_congr rfl fun r hr ↦ ?_, Finset.sum_const, card_filter_lt_local (by omega),
        smul_eq_mul]
      have hrt := (Finset.mem_filter.mp hr).2
      exact (hD'_val r (by omega)).trans (by simp [hrt])
    rw [hsum_lt]
    have hd_sub : n * t - 2 * t - d = (n - i.val - 2) * t := by
      calc n * t - 2 * t - i.val * t
          = (n - 2) * t - i.val * t := by rw [← Nat.sub_mul n 2 t]
        _ = (n - 2 - i.val) * t := by rw [← Nat.sub_mul (n - 2) i.val t]
        _ = (n - i.val - 2) * t := by rw [show n - 2 - i.val = n - i.val - 2 by omega]
    rw [hd_sub]; ring
  rw [hsum] at hC
  exact (exists_isFDRMC_transpose_iff ((residualDiagramB n t i j).dropLeftCols d) _ _).mp ⟨C, hC⟩

private lemma exists_isFDRMC_residualDiagramB_case2 (F : Type*) [Field F]
    (n t : ℕ) (i j : Fin n) :
    ∃ C, IsFDRMC F (residualDiagramB n t i j) 0 (2 * t) C :=
  ⟨⊥, bot_le, finrank_bot F _, fun _ hA hne ↦ (hne ((Submodule.mem_bot F).mp hA)).elim⟩

private lemma dropBottomRows_isFDRMC {F : Type*} [Field F] {m m' n k δ : ℕ} (hm : m' ≤ m)
    (D : RectFerrersDiagram m n)
    (hC : ∃ C, IsFDRMC F (D.clampShift m' n 0) k δ C) :
    ∃ C, IsFDRMC F D k δ C := by
  rcases hC with ⟨C, hC⟩; rw [isFDRMC_iff_local] at hC
  let φ : Matrix (Fin m') (Fin n) F →ₗ[F] Matrix (Fin m) (Fin n) F :=
    { toFun := fun A i j ↦ if hi : i.val < m' then A ⟨i.val, hi⟩ j else 0
      map_add' := fun A B ↦ by
        ext i j; change (if hi : i.val < m' then (A + B) _ _ else 0) =
          (if hi : i.val < m' then A _ _ else 0) + (if hi : i.val < m' then B _ _ else 0)
        by_cases hi : i.val < m' <;> simp [hi]
      map_smul' := fun c A ↦ by
        ext i j; change (if hi : i.val < m' then (c • A) _ _ else 0) =
          c • (if hi : i.val < m' then A _ _ else 0)
        by_cases hi : i.val < m' <;> simp [hi] }
  have hφ_apply (A : Matrix (Fin m') (Fin n) F) (i : Fin m) (j : Fin n) :
      φ A i j = if hi : i.val < m' then A ⟨i.val, hi⟩ j else 0 := rfl
  have hφ_inj : Function.Injective φ := by
    intro A B h; ext i j
    have hv := congr_fun (congr_fun h ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) j
    simpa [hφ_apply, i.isLt] using hv
  have hφ_rank (A : Matrix (Fin m') (Fin n) F) : (φ A).rank = A.rank := by
    rw [← Matrix.rank_transpose (φ A), ← Matrix.rank_transpose A]
    exact rank_eq_of_prefix_cols_B hm (φ A)ᵀ Aᵀ
      (fun j r ↦ by
        change (φ A) ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ j = A r j
        simp [hφ_apply, r.isLt])
      (fun _ r hr ↦ by change (φ A) r _ = 0; simp [hφ_apply, not_lt.mpr hr])
  refine ⟨C.map φ, ?_⟩
  rw [isFDRMC_iff_local]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩ i j hij; rw [hφ_apply]
    split_ifs with hi
    · refine hC.1 hA ⟨i.val, hi⟩ j ?_
      rw [RectFerrersDiagram.colHeight_clampShift]
      have hj0 : 0 + j.val < n := by simp
      simp only [hj0, ↓reduceDIte]
      have hj_eq : (⟨0 + j.val, hj0⟩ : Fin n) = j := Fin.ext (Nat.zero_add _)
      rw [hj_eq]
      exact min_le_of_right_le hij
    · rfl
  · rw [finrank_map_of_inj_B φ hφ_inj, hC.2.1]
  · rintro _ ⟨A, hA, rfl⟩ hne
    rw [hφ_rank]; exact hC.2.2 A hA fun h0 ↦ hne (by simp [h0])

private lemma exists_isFDRMC_residualDiagramB_case3 (F : Type*) [Field F] [Finite F]
    {n t : ℕ} (ht2 : 2 ≤ t) (hn : 5 ≤ n) {i j : Fin n} (hi : i.val = n - 3) (hij : i < j) :
    ∃ C, IsFDRMC F (residualDiagramB n t i j) (if j.val = n - 2 then 2 * t else t) (2 * t) C := by
  have hd : (n - 5) * t ≤ n * t - 2 * t := by
    have hmul : (n - 5 + 2) * t ≤ n * t := Nat.mul_le_mul_right t (by omega)
    have hadd : (n - 5) * t + 2 * t ≤ n * t := by simpa [Nat.add_mul] using hmul
    omega
  refine dropLeftCols_isFDRMC _ ((n - 5) * t) hd ?_
  have hsum_cols : n * t - 2 * t - (n - 5) * t = 2 * t + t := by
    have h1 : n - 5 + 3 = n - 2 := by omega
    calc n * t - 2 * t - (n - 5) * t
        = (n - 2) * t - (n - 5) * t := by rw [← Nat.sub_mul n 2 t]
      _ = (n - 5 + 3) * t - (n - 5) * t := by rw [h1]
      _ = ((n - 5) * t + 3 * t) - (n - 5) * t := by rw [Nat.add_mul]
      _ = 3 * t := Nat.add_sub_cancel_left _ _
      _ = 2 * t + t := by ring
  let D3 := ((residualDiagramB n t i j).dropLeftCols ((n - 5) * t)).castDim
    (by omega : 3 * t = t + 2 * t) hsum_cols
  by_cases hj : j.val = n - 2
  · simp only [hj, ↓reduceIte]
    refine castDim_isFDRMC (by omega : t + 2 * t = 3 * t) hsum_cols.symm (D₁ := D3)
      (by ext c; simp [D3]) ?_
    obtain ⟨C_A, hCA⟩ := exists_isLinearMRDCode F t (2 * t) t (by omega) (le_min le_rfl (by omega))
    have hCA_rm : IsLinearRankMetricCode F (2 * t) t C_A :=
      ⟨by rw [hCA.1, mrdBound_of_le (by omega : t ≤ 2 * t) (by omega : 1 ≤ t),
        show t + 1 - t = 1 by omega, mul_one], hCA.2⟩
    have hCB : IsLinearRankMetricCode F 0 (2 * t) (⊥ : Submodule F (Matrix (Fin t) (Fin t) F)) :=
      ⟨finrank_bot F _, fun _ hA hne ↦ (hne ((Submodule.mem_bot F).mp hA)).elim⟩
    let ψ : Matrix (Fin t) (Fin (2 * t)) F →ₗ[F] Matrix (Fin (2 * t)) (Fin t) F :=
      { toFun := fun A ↦ Aᵀ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hψ_rk : ∀ A ∈ C_A, A ≠ 0 → t ≤ (ψ A).rank := fun A hA hne ↦ by
      change t ≤ Aᵀ.rank; rw [Matrix.rank_transpose]; exact hCA_rm.2 A hA hne
    obtain ⟨C, hC⟩ := exists_isFDRMC_upperTriBlock D3 hCA_rm hCB ψ hψ_rk
      (fun r c hrc _ _ ↦ by
        exfalso
        rw [RectFerrersDiagram.colHeight_castDim, RectFerrersDiagram.colHeight_dropLeftCols,
          colHeight_residualDiagramB_local] at hrc
        have hr_lt := r.isLt
        split_ifs at hrc <;> omega)
      (fun _ c ↦ by
        rw [RectFerrersDiagram.colHeight_castDim, RectFerrersDiagram.colHeight_dropLeftCols,
          colHeight_residualDiagramB_local]
        split_ifs <;> omega)
      (fun r c hrc _ _ ↦ by
        exfalso
        rw [RectFerrersDiagram.colHeight_castDim, RectFerrersDiagram.colHeight_dropLeftCols,
          colHeight_residualDiagramB_local] at hrc
        have hnot1 : ¬ (n - 5) * t + (2 * t + c.val) < i.val * t := by
          rw [hi]
          have h2 : (n - 5) * t + 2 * t = (n - 3) * t := by
            have : n - 5 + 2 = n - 3 := by omega
            rw [← this, Nat.add_mul]
          omega
        have hnot2 : ¬ (n - 5) * t + (2 * t + c.val) < (j.val - 1) * t := by
          rw [hj, show n - 2 - 1 = n - 3 by omega]
          have h2 : (n - 5) * t + 2 * t = (n - 3) * t := by
            have : n - 5 + 2 = n - 3 := by omega
            rw [← this, Nat.add_mul]
          omega
        simp only [Fin.val_cast, hnot1, hnot2, ↓reduceIte] at hrc
        have := r.isLt; omega)
    rw [add_zero, show min (t + t) (2 * t) = 2 * t by omega] at hC
    exact ⟨C, hC⟩
  · have hj_last : j.val = n - 1 := by have := j.isLt; have := hij; omega
    simp only [hj, ↓reduceIte]
    refine castDim_isFDRMC (by omega : t + 2 * t = 3 * t) hsum_cols.symm (D₁ := D3)
      (by ext c; simp [D3]) ?_
    obtain ⟨C_M, hCM⟩ := exists_isLinearMRDCode F t t t (by omega) (le_min le_rfl le_rfl)
    have hCM_rm : IsLinearRankMetricCode F t t C_M :=
      ⟨by rw [hCM.1, mrdBound_of_le le_rfl (by omega : 1 ≤ t),
        show t + 1 - t = 1 by omega, mul_one], hCM.2⟩
    let padC : Matrix (Fin t) (Fin t) F →ₗ[F] Matrix (Fin t) (Fin (2 * t)) F :=
      { toFun := fun A r c ↦ if hc : t ≤ c.val then A r ⟨c.val - t, by omega⟩ else 0
        map_add' := fun A B ↦ by
          ext r c; change (if hc : t ≤ c.val then (A + B) _ _ else 0) =
            (if hc : t ≤ c.val then A _ _ else 0) + (if hc : t ≤ c.val then B _ _ else 0)
          by_cases hc : t ≤ c.val <;> simp [hc]
        map_smul' := fun s A ↦ by
          ext r c; change (if hc : t ≤ c.val then (s • A) _ _ else 0) =
            s • (if hc : t ≤ c.val then A _ _ else 0)
          by_cases hc : t ≤ c.val <;> simp [hc] }
    have hpadC_apply (A : Matrix (Fin t) (Fin t) F) (r : Fin t) (c : Fin (2 * t)) :
        padC A r c = if hc : t ≤ c.val then A r ⟨c.val - t, by omega⟩ else 0 := rfl
    have hpadC_inj : Function.Injective padC := fun A B h ↦ Matrix.ext fun r c ↦ by
      have hv := congr_fun (congr_fun h r) ⟨t + c.val, by omega⟩
      have hle : t ≤ (⟨t + c.val, by omega⟩ : Fin (2 * t)).val := Nat.le_add_right t c.val
      rw [hpadC_apply, hpadC_apply, dite_eq_left_of_eq_true (eq_true hle),
        dite_eq_left_of_eq_true (eq_true hle)] at hv
      have hsub : (⟨(⟨t + c.val, by omega⟩ : Fin (2 * t)).val - t, by omega⟩ : Fin t) = c :=
        Fin.ext (by dsimp; omega)
      simpa [hsub] using hv
    have hpadC_rk (A : Matrix (Fin t) (Fin t) F) : (padC A).rank = A.rank :=
      rank_eq_of_shift_cols_B t (by omega : t + t = 2 * t) (padC A) A
        (fun r c hc ↦ by rw [hpadC_apply, dite_eq_right_of_eq_false (eq_false (not_le.mpr hc))])
        (fun r c ↦ by
          have hle : t ≤ (⟨t + c.val, by omega⟩ : Fin (2 * t)).val := Nat.le_add_right t c.val
          rw [hpadC_apply, dite_eq_left_of_eq_true (eq_true hle)]
          congr 1; ext; dsimp; omega)
    let C_A := C_M.map padC
    have hCA : IsLinearRankMetricCode F t t C_A :=
      ⟨by rw [finrank_map_of_inj_B padC hpadC_inj, hCM_rm.1], fun _ ⟨A, hA, hAeq⟩ hne ↦ by
        subst hAeq; rw [hpadC_rk]; exact hCM_rm.2 A hA fun h0 ↦ hne (by simp [h0])⟩
    have hCB : IsLinearRankMetricCode F 0 (2 * t) (⊥ : Submodule F (Matrix (Fin t) (Fin t) F)) :=
      ⟨finrank_bot F _, fun _ hA hne ↦ (hne ((Submodule.mem_bot F).mp hA)).elim⟩
    let ψ : Matrix (Fin t) (Fin (2 * t)) F →ₗ[F] Matrix (Fin (2 * t)) (Fin t) F :=
      { toFun := fun A r c ↦
          if hr : r.val < t then A ⟨r.val, hr⟩ ⟨t + c.val, by omega⟩ else 0
        map_add' := fun A B ↦ by
          ext r c; change (if hr : r.val < t then (A + B) _ _ else 0) =
            (if hr : r.val < t then A _ _ else 0) + (if hr : r.val < t then B _ _ else 0)
          by_cases hr : r.val < t <;> simp [hr]
        map_smul' := fun s A ↦ by
          ext r c; change (if hr : r.val < t then (s • A) _ _ else 0) =
            s • (if hr : r.val < t then A _ _ else 0)
          by_cases hr : r.val < t <;> simp [hr] }
    have hψ_apply (A : Matrix (Fin t) (Fin (2 * t)) F) (r : Fin (2 * t)) (c : Fin t) :
        ψ A r c = if hr : r.val < t then A ⟨r.val, hr⟩ ⟨t + c.val, by omega⟩ else 0 := rfl
    have hψ_rk : ∀ A ∈ C_A, A ≠ 0 → t ≤ (ψ A).rank := fun _ ⟨B, hB, hBeq⟩ hne ↦ by
      subst hBeq
      have hB_ne : B ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hrk : (ψ (padC B)).rank = B.rank := by
        rw [← Matrix.rank_transpose (ψ (padC B)), ← Matrix.rank_transpose B]
        exact rank_eq_of_prefix_cols_B (by omega : t ≤ 2 * t) (ψ (padC B))ᵀ Bᵀ
          (fun c r ↦ by
            have hle : t ≤ (⟨t + c.val, by omega⟩ : Fin (2 * t)).val := Nat.le_add_right _ _
            change ψ (padC B) ⟨r.val, lt_of_lt_of_le r.isLt (by omega)⟩ c = B r c
            rw [hψ_apply, dite_eq_left_of_eq_true (eq_true r.isLt), hpadC_apply,
              dite_eq_left_of_eq_true (eq_true hle)]
            congr 1; exact Fin.ext (by dsimp; omega))
          (fun _ r hr ↦ by
            change ψ (padC B) r _ = 0
            rw [hψ_apply, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hr))])
      rw [hrk]; exact hCM_rm.2 B hB hB_ne
    obtain ⟨C, hC⟩ := exists_isFDRMC_upperTriBlock D3 hCA hCB ψ hψ_rk
      (fun r c hrc _ _ ↦ by
        exfalso
        rw [RectFerrersDiagram.colHeight_castDim, RectFerrersDiagram.colHeight_dropLeftCols,
          colHeight_residualDiagramB_local] at hrc
        have hr_lt := r.isLt; split_ifs at hrc <;> omega)
      (fun _ c ↦ by
        rw [RectFerrersDiagram.colHeight_castDim, RectFerrersDiagram.colHeight_dropLeftCols,
          colHeight_residualDiagramB_local]
        split_ifs <;> omega)
      (fun r c hrc _ ⟨B, _, hBeq⟩ ↦ by
        subst hBeq
        rw [RectFerrersDiagram.colHeight_castDim, RectFerrersDiagram.colHeight_dropLeftCols,
          colHeight_residualDiagramB_local] at hrc
        have hnot1 : ¬ (n - 5) * t + (2 * t + c.val) < i.val * t := by
          rw [hi]
          have h2 : (n - 5) * t + 2 * t = (n - 3) * t := by
            have : n - 5 + 2 = n - 3 := by omega
            rw [← this, Nat.add_mul]
          omega
        have hlt2 : (n - 5) * t + (2 * t + c.val) < (j.val - 1) * t := by
          rw [hj_last, show n - 1 - 1 = n - 2 by omega]
          have h4 : (n - 5) * t + 3 * t = (n - 2) * t := by
            have : n - 5 + 3 = n - 2 := by omega
            rw [← this, Nat.add_mul]
          have := c.isLt; omega
        simp only [Fin.val_cast, hnot1, hlt2, ↓reduceIte] at hrc
        have hnot_r : ¬ r.val < t := by omega
        rw [hψ_apply, dite_eq_right_of_eq_false (eq_false hnot_r)])
    rw [add_zero, show min (t + t) (2 * t) = 2 * t by omega] at hC
    exact ⟨C, hC⟩

private lemma exists_isFDRMC_residualDiagramB_case4_j1 (F : Type*) [Field F] [Finite F]
    {n t : ℕ} (ht2 : 2 ≤ t) (_hn : 5 ≤ n) {i j : Fin n} (hi : i.val = n - 4)
    (hj : j.val = n - 3) :
    ∃ C, IsFDRMC F (residualDiagramB n t i j)
      (if 6 ≤ n then 2 * t ^ 2 + 2 * t else t ^ 2 + 3 * t) (2 * t) C := by
  by_cases hn6 : 6 ≤ n
  · simp only [hn6, ↓reduceIte]
    have hd : (n - 6) * t ≤ n * t - 2 * t := by
      have hmul : (n - 6 + 2) * t ≤ n * t := Nat.mul_le_mul_right t (by omega)
      have hadd : (n - 6) * t + 2 * t ≤ n * t := by simpa [Nat.add_mul] using hmul
      omega
    refine dropLeftCols_isFDRMC _ ((n - 6) * t) hd ?_
    have hcols : n * t - 2 * t - (n - 6) * t = 4 * t := by
      have h1 : n - 6 + 4 = n - 2 := by omega
      calc n * t - 2 * t - (n - 6) * t
          = (n - 2) * t - (n - 6) * t := by rw [← Nat.sub_mul n 2 t]
        _ = (n - 6 + 4) * t - (n - 6) * t := by rw [h1]
        _ = ((n - 6) * t + 4 * t) - (n - 6) * t := by rw [Nat.add_mul]
        _ = 4 * t := Nat.add_sub_cancel_left _ _
    let D4 := ((residualDiagramB n t i j).dropLeftCols ((n - 6) * t)).castDim rfl hcols
    refine castDim_isFDRMC rfl hcols.symm (D₁ := D4) (by ext c; simp [D4]) ?_
    rw [← exists_isFDRMC_transpose_iff]
    let τ : ℕ → ℕ := fun | 0 => 1 | 1 => 2 * t | _ => 4 * t
    have hτ0 : τ 0 = 1 := rfl
    have hτ1 : τ 1 = 2 * t := rfl
    have hτ2 : τ 2 = 4 * t := rfl
    have hτ_mono : ∀ k < 2, τ k < τ (k + 1) := by
      intro k hk; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · rw [hτ0, hτ1]; omega
      · rw [hτ1, hτ2]; omega
    have hτ_dvd : ∀ k, 1 ≤ k → k < 2 → τ k ∣ τ (k + 1) := by
      intro k hk1 hk2; have : k = 1 := by omega
      subst this; exact ⟨2, show 4 * t = (2 * t) * 2 by ring⟩
    have hcolD4 (c : Fin (4 * t)) :
        D4.colHeight c = if c.val < 2 * t then t else 3 * t := by
      rw [RectFerrersDiagram.colHeight_castDim, RectFerrersDiagram.colHeight_dropLeftCols,
        colHeight_residualDiagramB_local]
      have hi_eq : i.val * t = (n - 6) * t + 2 * t := by
        rw [hi]; have : n - 6 + 2 = n - 4 := by omega
        rw [← this, Nat.add_mul]
      have hj_eq : (j.val - 1) * t = (n - 6) * t + 2 * t := by
        rw [hj]; have : n - 6 + 2 = n - 3 - 1 := by omega
        rw [← this, Nat.add_mul]
      simp only [Fin.val_cast, hi_eq, hj_eq]
      by_cases hc : c.val < 2 * t
      · simp [hc]
      · have hnot : ¬ (n - 6) * t + c.val < (n - 6) * t + 2 * t := by omega
        simp [hnot, hc]
    have hcolD4T (r : Fin (3 * t)) :
        D4.transpose.colHeight r = if r.val < 2 * t then 2 * t else 4 * t := by
      rw [RectFerrersDiagram.colHeight_transpose, rowWidth_eq_local]
      have hr_rev : r.rev.val = 3 * t - 1 - r.val := by rw [Fin.val_rev]; omega
      by_cases hr : r.val < 2 * t
      · have hflt : Finset.univ.filter (fun c : Fin (4 * t) ↦ r.rev.val < D4.colHeight c) =
            Finset.univ.filter (fun c : Fin (4 * t) ↦ 2 * t ≤ c.val) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcolD4 c]
          split_ifs with hc <;> omega
        have hflt_ico : Finset.univ.filter (fun c : Fin (4 * t) ↦ 2 * t ≤ c.val) =
            Finset.univ.filter (fun c : Fin (4 * t) ↦ 2 * t ≤ c.val ∧ c.val < 4 * t) := by
          ext c; simp
        rw [hflt, hflt_ico, card_filter_Ico_local (by omega) le_rfl]; simp [hr]; omega
      · have hflt : Finset.univ.filter (fun c : Fin (4 * t) ↦ r.rev.val < D4.colHeight c) =
            Finset.univ := by
          rw [Finset.filter_eq_self]; intro c _; rw [hcolD4 c]; split_ifs <;> omega
        rw [hflt, Finset.card_univ, Fintype.card_fin]; simp [hr]
    obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_dvd_chain F D4.transpose (δ := 2 * t)
      (by omega : 1 ≤ 2) τ hτ0 hτ_mono (by rw [hτ2]) hτ_dvd (by rw [hτ1]; omega)
      (by rw [hτ2]; omega) (by rw [hτ1]; omega) (by omega)
      (fun h ↦ by
        rw [hcolD4T, hτ1]
        have hlt : 3 * t - 2 * t < 2 * t := by omega
        simp only [hlt, ↓reduceIte]; exact le_rfl)
      (fun h ↦ by
        rw [hcolD4T, hτ1]
        split_ifs <;> omega)
      (fun k hk1 hk2 h ↦ by
        have hk1_eq : k = 1 := by omega
        subst hk1_eq
        rw [hcolD4T]
        have hlt : ¬ (τ 1 < 2 * t) := by rw [hτ1]; exact lt_irrefl _
        simp only [hlt, ↓reduceIte, hτ2]; exact le_rfl)
    have hsum : (∑ c ∈ Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < 3 * t - (2 * t - 1)),
        D4.transpose.colHeight c) = 2 * t ^ 2 + 2 * t := by
      have hflt : Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < 3 * t - (2 * t - 1)) =
          Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < t + 1) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hflt]
      have hconst : ∀ c ∈ Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < t + 1),
          D4.transpose.colHeight c = 2 * t := fun c hc ↦ by
        rw [hcolD4T]; have := (Finset.mem_filter.mp hc).2
        simp [show c.val < 2 * t by omega]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        card_filter_lt_local (by omega), smul_eq_mul]; ring
    exact ⟨C, by rwa [hsum] at hC⟩
  · have hn5 : n = 5 := by omega
    simp only [hn6, ↓reduceIte]
    have hcols : n * t - 2 * t = 3 * t := by rw [hn5, ← Nat.sub_mul]
    let D3 := (residualDiagramB n t i j).castDim rfl hcols
    refine castDim_isFDRMC rfl hcols.symm (D₁ := D3) (by ext c; simp [D3]) ?_
    have hcol : ∀ c : Fin (3 * t), 3 * t - (2 * t - 1) ≤ c.val → 3 * t ≤ D3.colHeight c := by
      intro c hc
      rw [RectFerrersDiagram.colHeight_castDim, colHeight_residualDiagramB_local]
      have hi1 : i.val = 1 := by rw [hi, hn5]
      have hj2 : j.val = 2 := by rw [hj, hn5]
      have h1 : ¬ c.val < i.val * t := by rw [hi1]; omega
      have h2 : ¬ c.val < (j.val - 1) * t := by rw [hj2]; omega
      simp [h1, h2]
    obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D3 le_rfl (by omega : 1 ≤ 2 * t)
      (by omega : 2 * t ≤ 3 * t) hcol
    have hsum : (∑ c ∈ Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < 3 * t - (2 * t - 1)),
        D3.colHeight c) = t ^ 2 + 3 * t := by
      have hval (c : Fin (3 * t)) (hc : c.val < t + 1) :
          D3.colHeight c = if c.val < t then t else 3 * t := by
        rw [RectFerrersDiagram.colHeight_castDim, colHeight_residualDiagramB_local]
        have hi1 : i.val = 1 := by rw [hi, hn5]
        have hj2 : j.val = 2 := by rw [hj, hn5]
        simp only [Fin.val_cast, hi1, hj2, one_mul, show 2 - 1 = 1 by rfl]
        by_cases hct : c.val < t <;> simp [hct]
      have hsplit : Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < 3 * t - (2 * t - 1)) =
          insert ⟨t, by omega⟩ (Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < t)) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hsplit, Finset.sum_insert (by simp), hval ⟨t, by omega⟩ (by dsimp; omega)]
      simp only [lt_irrefl, ↓reduceIte]
      have hlt_sum : ∑ c ∈ Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < t), D3.colHeight c =
          t * t := by
        have hconst : ∀ c ∈ Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < t),
            D3.colHeight c = t := fun c hc ↦ by
          have hlt := (Finset.mem_filter.mp hc).2
          exact (hval c (by omega)).trans (by simp [hlt])
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_filter_lt_local (by omega),
          smul_eq_mul]
      rw [hlt_sum]; ring
    exact ⟨C, by rwa [hsum] at hC⟩

private lemma exists_isFDRMC_residualDiagramB_case4_j2 (F : Type*) [Field F] [Finite F]
    {n t : ℕ} (_ht : Even t) (ht2 : 2 ≤ t) (_hn : 5 ≤ n) {i j : Fin n} (hi : i.val = n - 4)
    (hj : j.val = n - 2) :
    let _ : Fintype F := Fintype.ofFinite F
    ∃ C, IsFDRMC F (residualDiagramB n t i j)
      (if 6 ≤ n ∨ t = 2 ∨ 4 ≤ Fintype.card F then t ^ 2 + 2 * t else 3 * t) (2 * t) C := by
  let xF : Fintype F := Fintype.ofFinite F
  change ∃ C, IsFDRMC F (residualDiagramB n t i j)
    (if 6 ≤ n ∨ t = 2 ∨ 4 ≤ @Fintype.card F xF then t ^ 2 + 2 * t else 3 * t) (2 * t) C
  by_cases hn6 : 6 ≤ n
  · simp only [hn6, true_or, ↓reduceIte]
    have hd : (n - 6) * t ≤ n * t - 2 * t := by
      have hmul : (n - 6 + 2) * t ≤ n * t := Nat.mul_le_mul_right t (by omega)
      have hadd : (n - 6) * t + 2 * t ≤ n * t := by simpa [Nat.add_mul] using hmul
      omega
    refine dropLeftCols_isFDRMC _ ((n - 6) * t) hd ?_
    have hcols : n * t - 2 * t - (n - 6) * t = 4 * t := by
      have h1 : n - 6 + 4 = n - 2 := by omega
      calc n * t - 2 * t - (n - 6) * t
          = (n - 2) * t - (n - 6) * t := by rw [← Nat.sub_mul n 2 t]
        _ = (n - 6 + 4) * t - (n - 6) * t := by rw [h1]
        _ = ((n - 6) * t + 4 * t) - (n - 6) * t := by rw [Nat.add_mul]
        _ = 4 * t := Nat.add_sub_cancel_left _ _
    let D4 := ((residualDiagramB n t i j).dropLeftCols ((n - 6) * t)).castDim rfl hcols
    refine castDim_isFDRMC rfl hcols.symm (D₁ := D4) (by ext c; simp [D4]) ?_
    rw [← exists_isFDRMC_transpose_iff]
    let τ : ℕ → ℕ := fun | 0 => 1 | 1 => 2 * t | _ => 4 * t
    have hτ0 : τ 0 = 1 := rfl
    have hτ1 : τ 1 = 2 * t := rfl
    have hτ2 : τ 2 = 4 * t := rfl
    have hτ_mono : ∀ k < 2, τ k < τ (k + 1) := by
      intro k hk; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · rw [hτ0, hτ1]; omega
      · rw [hτ1, hτ2]; omega
    have hτ_dvd : ∀ k, 1 ≤ k → k < 2 → τ k ∣ τ (k + 1) := by
      intro k hk1 hk2; have : k = 1 := by omega
      subst this; exact ⟨2, show 4 * t = (2 * t) * 2 by ring⟩
    have hcolD4 (c : Fin (4 * t)) :
        D4.colHeight c = if c.val < 2 * t then t else if c.val < 3 * t then 2 * t else 3 * t := by
      rw [RectFerrersDiagram.colHeight_castDim, RectFerrersDiagram.colHeight_dropLeftCols,
        colHeight_residualDiagramB_local]
      have hi_eq : i.val * t = (n - 6) * t + 2 * t := by
        rw [hi]; have : n - 6 + 2 = n - 4 := by omega
        rw [← this, Nat.add_mul]
      have hj_eq : (j.val - 1) * t = (n - 6) * t + 3 * t := by
        rw [hj]; have : n - 6 + 3 = n - 2 - 1 := by omega
        rw [← this, Nat.add_mul]
      simp only [Fin.val_cast, hi_eq, hj_eq]
      by_cases h1 : c.val < 2 * t
      · simp [h1]
      · have hnot1 : ¬ (n - 6) * t + c.val < (n - 6) * t + 2 * t := by omega
        by_cases h2 : c.val < 3 * t
        · simp [hnot1, h1, h2]
        · have hnot2 : ¬ (n - 6) * t + c.val < (n - 6) * t + 3 * t := by omega
          simp [hnot1, hnot2, h1, h2]
    have hcolD4T (r : Fin (3 * t)) :
        D4.transpose.colHeight r =
          if r.val < t then t else if r.val < 2 * t then 2 * t else 4 * t := by
      rw [RectFerrersDiagram.colHeight_transpose, rowWidth_eq_local]
      have hr_rev : r.rev.val = 3 * t - 1 - r.val := by rw [Fin.val_rev]; omega
      by_cases h1 : r.val < t
      · have hflt : Finset.univ.filter (fun c : Fin (4 * t) ↦ r.rev.val < D4.colHeight c) =
            Finset.univ.filter (fun c : Fin (4 * t) ↦ 3 * t ≤ c.val) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcolD4 c]
          split_ifs <;> omega
        have hflt_ico : Finset.univ.filter (fun c : Fin (4 * t) ↦ 3 * t ≤ c.val) =
            Finset.univ.filter (fun c : Fin (4 * t) ↦ 3 * t ≤ c.val ∧ c.val < 4 * t) := by
          ext c; simp
        rw [hflt, hflt_ico, card_filter_Ico_local (by omega) le_rfl]; simp [h1]; omega
      · by_cases h2 : r.val < 2 * t
        · have hflt : Finset.univ.filter (fun c : Fin (4 * t) ↦ r.rev.val < D4.colHeight c) =
              Finset.univ.filter (fun c : Fin (4 * t) ↦ 2 * t ≤ c.val) := by
            ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcolD4 c]
            split_ifs <;> omega
          have hflt_ico : Finset.univ.filter (fun c : Fin (4 * t) ↦ 2 * t ≤ c.val) =
              Finset.univ.filter (fun c : Fin (4 * t) ↦ 2 * t ≤ c.val ∧ c.val < 4 * t) := by
            ext c; simp
          rw [hflt, hflt_ico, card_filter_Ico_local (by omega) le_rfl]; simp [h1, h2]; omega
        · have hflt : Finset.univ.filter (fun c : Fin (4 * t) ↦ r.rev.val < D4.colHeight c) =
              Finset.univ := by
            rw [Finset.filter_eq_self]; intro c _; rw [hcolD4 c]; split_ifs <;> omega
          rw [hflt, Finset.card_univ, Fintype.card_fin]; simp [h1, h2]
    obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_dvd_chain F D4.transpose (δ := 2 * t)
      (by omega : 1 ≤ 2) τ hτ0 hτ_mono (by rw [hτ2]) hτ_dvd (by rw [hτ1]; omega)
      (by rw [hτ2]; omega) (by rw [hτ1]; omega) (by omega)
      (fun h ↦ by
        rw [hcolD4T, hτ1]
        have hlt1 : ¬ (3 * t - 2 * t < t) := by omega
        have hlt2 : 3 * t - 2 * t < 2 * t := by omega
        simp only [hlt1, ↓reduceIte, hlt2]; exact le_rfl)
      (fun h ↦ by
        rw [hcolD4T, hτ1]
        have hlt1 : ¬ (3 * t - 2 * t + 1 < t) := by omega
        simp only [hlt1, ↓reduceIte]; split_ifs <;> omega)
      (fun k hk1 hk2 h ↦ by
        have hk1_eq : k = 1 := by omega
        subst hk1_eq
        rw [hcolD4T]
        have hlt1 : ¬ (τ 1 < t) := by rw [hτ1]; omega
        have hlt2 : ¬ (τ 1 < 2 * t) := by rw [hτ1]; exact lt_irrefl _
        simp only [hlt1, ↓reduceIte, hlt2, hτ2]; exact le_rfl)
    have hsum : (∑ c ∈ Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < 3 * t - (2 * t - 1)),
        D4.transpose.colHeight c) = t ^ 2 + 2 * t := by
      have hsplit : Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < 3 * t - (2 * t - 1)) =
          insert ⟨t, by omega⟩ (Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < t)) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hsplit, Finset.sum_insert (by simp), hcolD4T]
      have hlt1 : ¬ t < t := lt_irrefl t
      have hlt2 : t < 2 * t := by omega
      simp only [hlt1, ↓reduceIte, hlt2]
      have hlt_sum : ∑ c ∈ Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < t),
          D4.transpose.colHeight c = t * t := by
        have hconst : ∀ c ∈ Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < t),
            D4.transpose.colHeight c = t := fun c hc ↦ by
          rw [hcolD4T]; simp [(Finset.mem_filter.mp hc).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          card_filter_lt_local (by omega), smul_eq_mul]
      rw [hlt_sum]; ring
    exact ⟨C, by rwa [hsum] at hC⟩
  · have hn5 : n = 5 := by omega
    have hcols : n * t - 2 * t = 3 * t := by rw [hn5, ← Nat.sub_mul]
    have hD_eq (c : Fin (3 * t)) :
        ((residualDiagramB n t i j).castDim rfl hcols).colHeight c =
          if c.val < t then t else if c.val < 2 * t then 2 * t else 3 * t := by
      rw [RectFerrersDiagram.colHeight_castDim, colHeight_residualDiagramB_local]
      have hi1 : i.val = 1 := by rw [hi, hn5]
      have hj3 : j.val = 3 := by rw [hj, hn5]
      simp only [Fin.val_cast, hi1, hj3, one_mul, show 3 - 1 = 2 by rfl]
    by_cases ht_eq : t = 2
    · subst ht_eq
      simp only [true_or, or_true, ↓reduceIte]
      have hcols6 : n * 2 - 2 * 2 = 6 := by rw [hn5]
      have hrows6 : 3 * 2 = 6 := by decide
      let D6 := (residualDiagramB n 2 i j).castDim hrows6 hcols6
      have hD6 : D6 = diag224466 := by
        refine RectFerrersDiagram.ext (funext fun c ↦ ?_)
        rw [RectFerrersDiagram.colHeight_castDim, colHeight_residualDiagramB_local]
        have hi1 : i.val = 1 := by rw [hi, hn5]
        have hj3 : j.val = 3 := by rw [hj, hn5]
        simp only [Fin.val_cast, hi1, hj3, one_mul, show (3 - 1) * 2 = 4 by decide]
        fin_cases c <;> decide
      obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_224466 F
      rw [← hD6] at hC
      let eR := Matrix.reindexLinearEquiv F F (finCongr hrows6.symm) (finCongr hcols6.symm)
      refine ⟨C.map eR.toLinearMap, ?_⟩; rw [isFDRMC_iff_local] at hC ⊢
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨A, hA, rfl⟩ a b hab
        exact hC.1 hA (Fin.cast hrows6 a) (Fin.cast hcols6 b) (by simpa [D6] using hab)
      · rw [LinearEquiv.finrank_map_eq, hC.2.1]; decide
      · rintro _ ⟨A, hA, rfl⟩ hne
        have hr := hC.2.2 A hA fun h0 ↦ hne (by simp [h0])
        change 2 * 2 ≤ (Matrix.reindex (finCongr hrows6.symm) (finCongr hcols6.symm) A).rank
        rw [Matrix.rank_reindex]; exact hr
    · by_cases hq4 : 4 ≤ @Fintype.card F xF
      · simp only [hn6, ht_eq, hq4, or_true, ↓reduceIte]
        refine castDim_isFDRMC rfl hcols.symm
          (D₁ := (residualDiagramB n t i j).castDim rfl hcols) (by ext c; simp) ?_
        let μ : Fin 3 → ℕ := ![t, t, t]
        let k : Fin 3 → ℕ := ![1, 2, 3]
        have hk_mono : StrictMono k := fun a b h ↦ by
          fin_cases a <;> fin_cases b <;> revert h <;> decide
        have hsum : ∑ s : Fin 3, μ s = 3 * t := by
          simp [μ, Fin.sum_univ_three]; ring
        have hsup : Finset.univ.sup μ = t := by
          apply le_antisymm (Finset.sup_le fun s _ ↦ by fin_cases s <;> exact le_rfl)
            (Finset.le_sup (Finset.mem_univ (0 : Fin 3)))
        have hk_last : k ⟨3 - 1, by omega⟩ * Finset.univ.sup μ = 3 * t := by
          simp [k, hsup]
        have hD_bm : (blockMultiplesDiagram (by omega : 1 ≤ 3) μ k hk_mono).castDim hk_last hsum =
            (residualDiagramB n t i j).castDim rfl hcols := by
          refine RectFerrersDiagram.ext (funext fun c ↦ ?_)
          rw [RectFerrersDiagram.colHeight_castDim, hD_eq c,
            colHeight_blockMultiplesDiagram_local, hsup]
          have hfin_eq : ∀ q : (s : Fin 3) × Fin (μ s), (finSigmaFinEquiv q).val =
              match q.1 with
              | 0 => q.2.val
              | 1 => t + q.2.val
              | 2 => 2 * t + q.2.val := by
            rintro ⟨⟨s, hs⟩, x⟩
            rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
            · simp [finSigmaFinEquiv_apply]
            · simp [finSigmaFinEquiv_apply, μ]
            · simp [finSigmaFinEquiv_apply, Fin.sum_univ_two, μ]; ring
          set q := finSigmaFinEquiv.symm (Fin.cast hsum.symm c)
          have hqc : c.val = (finSigmaFinEquiv q).val := by
            dsimp [q]; rw [Equiv.apply_symm_apply]; rfl
          have hqval : c.val = match q.1 with
              | 0 => q.2.val
              | 1 => t + q.2.val
              | 2 => 2 * t + q.2.val := hqc.trans (hfin_eq q)
          have hμ0 : μ 0 = t := rfl
          have hμ1 : μ 1 = t := rfl
          rcases q with ⟨q1, q2⟩
          fin_cases q1
          · have hc1 : c.val < t := by rw [hqval, ← hμ0]; exact q2.isLt
            simp [hc1, k]
          · have hq2lt' : q2.val < t := by rw [← hμ1]; exact q2.isLt
            have hqval' : c.val = t + q2.val := hqval
            have hc1 : ¬ c.val < t := by
              rw [hqval']; exact Nat.not_lt.mpr (Nat.le_add_right t q2.val)
            have hc2 : c.val < 2 * t := by
              rw [hqval', two_mul]; exact Nat.add_lt_add_left hq2lt' t
            simp only [hc1, ↓reduceIte, hc2, k]; rfl
          · have hqval' : c.val = 2 * t + q2.val := hqval
            have hc1 : ¬ c.val < t := by
              rw [hqval']
              exact Nat.not_lt.mpr (le_trans (by omega) (Nat.le_add_right (2 * t) q2.val))
            have hc2 : ¬ c.val < 2 * t := by
              rw [hqval']; exact Nat.not_lt.mpr (Nat.le_add_right (2 * t) q2.val)
            simp only [hc1, ↓reduceIte, hc2, k]; rfl
        obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_block_multiples F (by omega : 1 ≤ 3) μ k
          (fun s ↦ by fin_cases s <;> dsimp [μ] <;> omega)
          (fun s ↦ by fin_cases s <;> decide) hk_mono (by dsimp [k]; omega)
          (by omega : 1 ≤ 2 * t) (by rw [hsum]; omega)
        let eR := Matrix.reindexLinearEquiv F F (finCongr hk_last) (finCongr hsum)
        have hdim : (∑ c ∈ Finset.univ.filter (fun c : Fin (∑ s : Fin 3, μ s) ↦
            c.val < (∑ s : Fin 3, μ s) - (2 * t - 1)),
            (blockMultiplesDiagram (by omega : 1 ≤ 3) μ k hk_mono).colHeight c) =
            t ^ 2 + 2 * t := by
          have hcol (c : Fin (∑ s : Fin 3, μ s)) :
              (blockMultiplesDiagram (by omega : 1 ≤ 3) μ k hk_mono).colHeight c =
                ((residualDiagramB n t i j).castDim rfl hcols).colHeight (Fin.cast hsum c) := by
            have := congrArg (fun X : RectFerrersDiagram (3 * t) (3 * t) ↦
              X.colHeight (Fin.cast hsum c)) hD_bm
            simpa [RectFerrersDiagram.colHeight_castDim] using this
          rw [Finset.sum_congr rfl fun c _ ↦ hcol c]
          have heq := Finset.sum_equiv (Fin.castOrderIso hsum).toEquiv
            (s := Finset.univ.filter (fun c : Fin (∑ s : Fin 3, μ s) ↦
              c.val < (∑ s : Fin 3, μ s) - (2 * t - 1)))
            (t := Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < 3 * t - (2 * t - 1)))
            (f := fun c ↦
              ((residualDiagramB n t i j).castDim rfl hcols).colHeight (Fin.cast hsum c))
            (g := fun c ↦ ((residualDiagramB n t i j).castDim rfl hcols).colHeight c)
            (fun c ↦ by simp [hsum]) (fun _ _ ↦ rfl)
          rw [heq]
          have hsplit : Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < 3 * t - (2 * t - 1)) =
              insert ⟨t, by omega⟩ (Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < t)) := by
            ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          rw [hsplit, Finset.sum_insert (by simp), hD_eq]
          have hlt1 : ¬ (t < t) := lt_irrefl t
          have hlt2 : t < 2 * t := by omega
          simp only [hlt1, ↓reduceIte, hlt2]
          have hlt_sum : ∑ c ∈ Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < t),
              ((residualDiagramB n t i j).castDim rfl hcols).colHeight c = t * t := by
            have hconst : ∀ c ∈ Finset.univ.filter (fun c : Fin (3 * t) ↦ c.val < t),
                ((residualDiagramB n t i j).castDim rfl hcols).colHeight c = t := fun c hc ↦ by
              rw [hD_eq c]; simp [(Finset.mem_filter.mp hc).2]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const,
              card_filter_lt_local (by omega), smul_eq_mul]
          rw [hlt_sum]; ring
        refine ⟨C.map eR.toLinearMap, ?_⟩; rw [isFDRMC_iff_local] at hC ⊢
        refine ⟨?_, ?_, ?_⟩
        · rintro _ ⟨A, hA, rfl⟩ a b hab
          rw [← hD_bm, RectFerrersDiagram.colHeight_castDim] at hab
          exact hC.1 hA (Fin.cast hk_last.symm a) (Fin.cast hsum.symm b) (by simpa using hab)
        · rw [LinearEquiv.finrank_map_eq, hC.2.1, hdim]
        · rintro _ ⟨A, hA, rfl⟩ hne
          have hr := hC.2.2 A hA fun h0 ↦ hne (by simp [h0])
          change 2 * t ≤ (Matrix.reindex (finCongr hk_last) (finCongr hsum) A).rank
          rw [Matrix.rank_reindex]; exact hr
      · simp only [hn6, ht_eq, hq4, or_self, ↓reduceIte]
        refine castDim_isFDRMC rfl hcols.symm
          (D₁ := (residualDiagramB n t i j).castDim rfl hcols) (by ext c; simp) ?_
        obtain ⟨C₁, hC₁⟩ := exists_isLinearMRDCode F t t t (by omega) (le_min le_rfl le_rfl)
        obtain ⟨C₂, hC₂⟩ := exists_isLinearMRDCode F (2 * t) (2 * t) (2 * t)
          (by omega) (le_min le_rfl le_rfl)
        have hC₁_rm : IsLinearRankMetricCode F t t C₁ :=
          ⟨by rw [hC₁.1, mrdBound_of_le le_rfl (by omega : 1 ≤ t),
            show t + 1 - t = 1 by omega, mul_one], hC₁.2⟩
        have hC₂_rm : IsLinearRankMetricCode F (2 * t) (2 * t) C₂ :=
          ⟨by rw [hC₂.1, mrdBound_of_le le_rfl (by omega : 1 ≤ 2 * t),
            show 2 * t + 1 - 2 * t = 1 by omega, mul_one], hC₂.2⟩
        let pad : Matrix (Fin t) (Fin t) F →ₗ[F] Matrix (Fin (2 * t)) (Fin t) F :=
          { toFun := fun A a b ↦ if ha : a.val < t then A ⟨a.val, ha⟩ b else 0
            map_add' := fun A B ↦ by
              ext a b; change (if ha : a.val < t then (A + B) _ _ else 0) =
                (if ha : a.val < t then A _ _ else 0) + (if ha : a.val < t then B _ _ else 0)
              by_cases ha : a.val < t <;> simp [ha]
            map_smul' := fun s A ↦ by
              ext a b; change (if ha : a.val < t then (s • A) _ _ else 0) =
                s • (if ha : a.val < t then A _ _ else 0)
              by_cases ha : a.val < t <;> simp [ha] }
        have hpad_apply (A : Matrix (Fin t) (Fin t) F) (a : Fin (2 * t)) (b : Fin t) :
            pad A a b = if ha : a.val < t then A ⟨a.val, ha⟩ b else 0 := rfl
        have hpad_inj : Function.Injective pad := fun A B h ↦ Matrix.ext fun a b ↦ by
          have hv := congr_fun (congr_fun h ⟨a.val, by omega⟩) b
          have ha : (⟨a.val, by omega⟩ : Fin (2 * t)).val < t := a.isLt
          rw [hpad_apply, hpad_apply, dite_eq_left_of_eq_true (eq_true ha),
            dite_eq_left_of_eq_true (eq_true ha)] at hv
          exact hv
        have hpad_rk (A : Matrix (Fin t) (Fin t) F) : (pad A).rank = A.rank := by
          rw [← Matrix.rank_transpose (pad A), ← Matrix.rank_transpose A]
          exact rank_eq_of_prefix_cols_B (by omega : t ≤ 2 * t) (pad A)ᵀ Aᵀ
            (fun _ a ↦ by
              change pad A ⟨a.val, by omega⟩ _ = _
              rw [hpad_apply, dite_eq_left_of_eq_true (eq_true a.isLt)]; rfl)
            (fun _ a ha ↦ by
              change pad A a _ = 0
              rw [hpad_apply, dite_eq_right_of_eq_false (eq_false (not_lt.mpr ha))])
        let C_A := C₁.map pad
        have hCA : IsLinearRankMetricCode F t t C_A :=
          ⟨by rw [finrank_map_of_inj_B pad hpad_inj, hC₁_rm.1], fun _ ⟨A, hA, hAeq⟩ hne ↦ by
            subst hAeq; rw [hpad_rk]; exact hC₁_rm.2 A hA fun h0 ↦ hne (by simp [h0])⟩
        let ψ : Matrix (Fin (2 * t)) (Fin t) F →ₗ[F] Matrix (Fin t) (Fin (2 * t)) F :=
          { toFun := fun A a b ↦
              if hb : t ≤ b.val then A ⟨a.val, by omega⟩ ⟨b.val - t, by omega⟩ else 0
            map_add' := fun A B ↦ by
              ext a b; change (if hb : t ≤ b.val then (A + B) _ _ else 0) =
                (if hb : t ≤ b.val then A _ _ else 0) + (if hb : t ≤ b.val then B _ _ else 0)
              by_cases hb : t ≤ b.val <;> simp [hb]
            map_smul' := fun s A ↦ by
              ext a b; change (if hb : t ≤ b.val then (s • A) _ _ else 0) =
                s • (if hb : t ≤ b.val then A _ _ else 0)
              by_cases hb : t ≤ b.val <;> simp [hb] }
        have hψ_apply (A : Matrix (Fin (2 * t)) (Fin t) F) (a : Fin t) (b : Fin (2 * t)) :
            ψ A a b = if hb : t ≤ b.val then A ⟨a.val, by omega⟩ ⟨b.val - t, by omega⟩ else 0 :=
          rfl
        have hψ_rk : ∀ M ∈ C_A, M ≠ 0 → t ≤ (ψ M).rank := fun _ ⟨A, hA, hAeq⟩ hne ↦ by
          subst hAeq
          have hA_ne : A ≠ 0 := fun h0 ↦ hne (by simp [h0])
          have hrk : (ψ (pad A)).rank = A.rank :=
            rank_eq_of_shift_cols_B t (by omega : t + t = 2 * t) (ψ (pad A)) A
              (fun _ b hb ↦ by
                rw [hψ_apply, dite_eq_right_of_eq_false (eq_false (not_le.mpr hb))])
              (fun a b ↦ by
                have hle : t ≤ (⟨t + b.val, by omega⟩ : Fin (2 * t)).val := Nat.le_add_right _ _
                have ha : (⟨a.val, by omega⟩ : Fin (2 * t)).val < t := a.isLt
                rw [hψ_apply, dite_eq_left_of_eq_true (eq_true hle), hpad_apply,
                  dite_eq_left_of_eq_true (eq_true ha)]
                congr 1; exact Fin.ext (by dsimp; omega))
          rw [hrk]; exact hC₁_rm.2 A hA hA_ne
        let D3t := (residualDiagramB n t i j).castDim rfl hcols
        let D3' := D3t.castDim (by omega : 3 * t = 2 * t + t) (by omega : 3 * t = t + 2 * t)
        obtain ⟨C, hC⟩ := exists_isFDRMC_upperTriBlock D3' hCA hC₂_rm ψ hψ_rk
          (fun a b hab _ ⟨A, _, hAeq⟩ ↦ by
            subst hAeq
            change D3t.colHeight (Fin.cast (by omega : t + 2 * t = 3 * t)
              ⟨b.val, by omega⟩) ≤ a.val at hab
            change ((residualDiagramB n t i j).castDim rfl hcols).colHeight _ ≤ a.val at hab
            rw [hD_eq] at hab
            have hlt : (Fin.cast (by omega : t + 2 * t = 3 * t)
                (⟨b.val, by omega⟩ : Fin (t + 2 * t))).val < t := b.isLt
            simp only [hlt, ↓reduceIte] at hab
            rw [hpad_apply, dite_eq_right_of_eq_false (eq_false (not_lt.mpr hab))])
          (fun _ b ↦ by
            let cb : Fin (3 * t) :=
              Fin.cast (by omega : t + 2 * t = 3 * t) ⟨t + b.val, by omega⟩
            change 2 * t ≤ D3t.colHeight cb
            rw [hD_eq]
            have hnot : ¬ cb.val < t := by dsimp [cb]; omega
            simp only [hnot, ↓reduceIte]; split_ifs <;> omega)
          (fun a b hab _ _ ↦ by
            let cb : Fin (3 * t) :=
              Fin.cast (by omega : t + 2 * t = 3 * t) ⟨t + b.val, by omega⟩
            change D3t.colHeight cb ≤ 2 * t + a.val at hab
            rw [hD_eq] at hab
            by_cases hb : t ≤ b.val
            · exfalso
              have hnot1 : ¬ cb.val < t := by dsimp [cb]; omega
              have hnot2 : ¬ cb.val < 2 * t := by dsimp [cb]; omega
              simp only [hnot1, ↓reduceIte, hnot2] at hab
              have := a.isLt; omega
            · rw [hψ_apply, dite_eq_right_of_eq_false (eq_false hb)])
        have hrows3' : 2 * t + t = 3 * t := by ring
        have hcols3' : t + 2 * t = 3 * t := by ring
        have hmin3' : min (t + t) (2 * t) = 2 * t := by omega
        let eR := Matrix.reindexLinearEquiv F F (finCongr hrows3') (finCongr hcols3')
        refine ⟨C.map eR.toLinearMap, ?_⟩
        rw [isFDRMC_iff_local] at hC ⊢
        refine ⟨?_, ?_, ?_⟩
        · rintro _ ⟨A, hA, rfl⟩ a b hab
          exact hC.1 hA (Fin.cast hrows3'.symm a) (Fin.cast hcols3'.symm b)
            (by simpa [D3', D3t] using hab)
        · rw [LinearEquiv.finrank_map_eq, hC.2.1, hcols3']
        · rintro _ ⟨A, hA, rfl⟩ hne
          have hr := hC.2.2 A hA fun h0 ↦ hne (by simp [h0])
          rw [hmin3'] at hr
          change 2 * t ≤ (Matrix.reindex (finCongr hrows3') (finCongr hcols3') A).rank
          rw [Matrix.rank_reindex]; exact hr

private lemma exists_isFDRMC_residualDiagramB_case4_j3 (F : Type*) [Field F] [Finite F]
    {n t : ℕ} (ht2 : 2 ≤ t) (_hn : 5 ≤ n) {i j : Fin n} (hi : i.val = n - 4)
    (hj : j.val = n - 1) :
    ∃ C, IsFDRMC F (residualDiagramB n t i j) (2 * t) (2 * t) C := by
  have hd : (n - 4) * t ≤ n * t - 2 * t := by
    have hmul : (n - 4 + 2) * t ≤ n * t := Nat.mul_le_mul_right t (by omega)
    have hadd : (n - 4) * t + 2 * t ≤ n * t := by simpa [Nat.add_mul] using hmul
    omega
  refine dropLeftCols_isFDRMC _ ((n - 4) * t) hd ?_
  have hcols : n * t - 2 * t - (n - 4) * t = 2 * t := by
    have h1 : n - 4 + 2 = n - 2 := by omega
    calc n * t - 2 * t - (n - 4) * t
        = (n - 2) * t - (n - 4) * t := by rw [← Nat.sub_mul n 2 t]
      _ = (n - 4 + 2) * t - (n - 4) * t := by rw [h1]
      _ = ((n - 4) * t + 2 * t) - (n - 4) * t := by rw [Nat.add_mul]
      _ = 2 * t := Nat.add_sub_cancel_left _ _
  let D2 := ((residualDiagramB n t i j).dropLeftCols ((n - 4) * t)).castDim rfl hcols
  refine castDim_isFDRMC rfl hcols.symm (D₁ := D2) (by ext c; simp [D2]) ?_
  have hcol : ∀ c : Fin (2 * t), 2 * t - (2 * t - 1) ≤ c.val → 2 * t ≤ D2.colHeight c := by
    intro c _
    rw [RectFerrersDiagram.colHeight_castDim, RectFerrersDiagram.colHeight_dropLeftCols,
      colHeight_residualDiagramB_local]
    have hnot1 : ¬ (n - 4) * t + c.val < i.val * t := by
      rw [hi]; exact Nat.not_lt.mpr (Nat.le_add_right _ _)
    have hj_sub : (n - 4) * t + 2 * t = (j.val - 1) * t := by
      have h1 : j.val - 1 = n - 4 + 2 := by rw [hj]; omega
      rw [h1, Nat.add_mul]
    have hlt_c : (n - 4) * t + c.val < (j.val - 1) * t := by
      rw [← hj_sub]; exact Nat.add_lt_add_left c.isLt _
    simp only [Fin.val_cast, hnot1, ↓reduceIte, hlt_c]
    exact le_rfl
  obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D2 (by omega : 2 * t ≤ 3 * t)
    (by omega : 1 ≤ 2 * t) le_rfl hcol
  have hsum : (∑ c ∈ Finset.univ.filter (fun c : Fin (2 * t) ↦ c.val < 2 * t - (2 * t - 1)),
      D2.colHeight c) = 2 * t := by
    have hflt : Finset.univ.filter (fun c : Fin (2 * t) ↦ c.val < 2 * t - (2 * t - 1)) =
        {⟨0, by omega⟩} := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [hflt, Finset.sum_singleton, RectFerrersDiagram.colHeight_castDim,
      RectFerrersDiagram.colHeight_dropLeftCols, colHeight_residualDiagramB_local]
    have hnot1 : ¬ (n - 4) * t + 0 < i.val * t := by rw [hi]; omega
    have hlt2 : (n - 4) * t + 0 < (j.val - 1) * t := by
      rw [hj]; have hsub : n - 1 - 1 = n - 2 := by omega
      have hsub2 : n - 4 + 2 = n - 2 := by omega
      have hmul : (n - 2) * t = (n - 4) * t + 2 * t := by rw [← hsub2, Nat.add_mul]
      rw [hsub, hmul]; omega
    simp only [Fin.val_cast, hnot1, hlt2, ↓reduceIte]
  exact ⟨C, by rwa [hsum] at hC⟩

theorem exists_isFDRMC_residualDiagramB (F : Type*) [Field F] [Finite F]
    {n t : ℕ} (ht : Even t) (ht2 : 2 ≤ t) (hn : 5 ≤ n) {i j : Fin n} (hij : i < j) :
    let _ : Fintype F := Fintype.ofFinite F
    ∃ C : Submodule F (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F),
      IsFDRMC F (residualDiagramB n t i j) (dimB n t (Fintype.card F) i.val j.val) (2 * t) C := by
  let _ : Fintype F := Fintype.ofFinite F
  dsimp only [dimB]
  by_cases hi1 : i.val + 4 ≤ n - 1
  · simp only [hi1, ↓reduceIte]
    exact exists_isFDRMC_residualDiagramB_case1 F ht ht2 hn hij hi1
  · have hnot1 : ¬ i.val + 4 ≤ n - 1 := hi1
    simp only [hnot1, ↓reduceIte]
    by_cases hi2 : i.val = n - 2
    · simp only [hi2, ↓reduceIte]
      exact exists_isFDRMC_residualDiagramB_case2 F n t i j
    · simp only [hi2, ↓reduceIte]
      by_cases hi3 : i.val = n - 3
      · simp only [hi3, ↓reduceIte]
        exact exists_isFDRMC_residualDiagramB_case3 F ht2 hn hi3 hij
      · have hi4 : i.val = n - 4 := by have := hij; have := j.isLt; omega
        simp only [hi3, ↓reduceIte]
        by_cases hj1 : j.val = n - 3
        · simp only [hj1, ↓reduceIte]
          exact exists_isFDRMC_residualDiagramB_case4_j1 F ht2 hn hi4 hj1
        · simp only [hj1, ↓reduceIte]
          by_cases hj2 : j.val = n - 2
          · simp only [hj2, ↓reduceIte]
            exact exists_isFDRMC_residualDiagramB_case4_j2 F ht ht2 hn hi4 hj2
          · have hj3 : j.val = n - 1 := by
              have hij' : i.val < j.val := hij; have := j.isLt; omega
            simp only [hj2, ↓reduceIte]
            exact exists_isFDRMC_residualDiagramB_case4_j3 F ht2 hn hi4 hj3

/-- Exact closed-form cardinality $|\mathscr{B}|$ of Section 3.2.1 (lines 681–686), expressed
using 0-indexed $i < j$ (where paper 1-indexed $(i', j') = (i+1, j+1)$). -/
@[expose] def cardBFormula (n t q : ℕ) : ℕ :=
  if 6 ≤ n then
    (∑ i ∈ Finset.range (n - 4), ∑ j ∈ Finset.Ico (i + 1) n,
      q ^ ((n - i - 2) * t + (n - 1 - j) * t ^ 2)) +
      q ^ (2 * t ^ 2 + 2 * t) + q ^ (t ^ 2 + 2 * t) + 2 * q ^ (2 * t) + q ^ t + 1
  else if t = 2 then
    q ^ 18 + q ^ 14 + 2 * q ^ 10 + q ^ 8 + q ^ 6 + 2 * q ^ 4 + q ^ 2 + 1
  else if 4 ≤ q then
    (∑ j ∈ Finset.Ico 1 5, q ^ (3 * t + (4 - j) * t ^ 2)) +
      q ^ (t ^ 2 + 3 * t) + q ^ (t ^ 2 + 2 * t) + 2 * q ^ (2 * t) + q ^ t + 1
  else
    (∑ j ∈ Finset.Ico 1 5, q ^ (3 * t + (4 - j) * t ^ 2)) +
      q ^ (t ^ 2 + 3 * t) + q ^ (3 * t) + 2 * q ^ (2 * t) + q ^ t + 1

private lemma exists_ordered_pairVec_of_mem_weightTwoVectors {n : ℕ} (v : Fin n → Fin 2)
    (hv : v ∈ weightTwoVectors n) :
    ∃ a b : Fin n, a < b ∧ v = pairVec a b := by
  have hcard : (pivotFinset v).card = 2 := mem_weightTwoVectors_iff.mp hv
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hcard
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · refine ⟨x, y, hlt, binVec_ext_of_pivotFinset ?_⟩
    rw [hset, pivotFinset_pairVec]
  · refine ⟨y, x, hgt, binVec_ext_of_pivotFinset ?_⟩
    rw [hset, pivotFinset_pairVec, Finset.pair_comm]

theorem sum_ordered_pairs_eq_sum_dimB {n : ℕ} (_hn : 5 ≤ n) (f : ℕ → ℕ → ℕ) :
    (∑ v ∈ weightTwoVectors n,
        ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ pairVec p.1 p.2 = v)),
          f p.1.val p.2.val) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i + 1) n, f i j := by
  let S := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have hmap : ∑ v ∈ weightTwoVectors n,
      ∑ p ∈ S.filter (fun p ↦ pairVec p.1 p.2 = v), f p.1.val p.2.val =
      ∑ p ∈ S, f p.1.val p.2.val := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := weightTwoVectors n)
      (g := fun p : Fin n × Fin n ↦ pairVec p.1 p.2)
      (f := fun p : Fin n × Fin n ↦ f p.1.val p.2.val)
      (fun p hp ↦ pairVec_mem_weightTwoVectors (Finset.mem_filter.mp hp).2.ne)]
  have hS : ∑ v ∈ weightTwoVectors n,
        ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ pairVec p.1 p.2 = v)),
          f p.1.val p.2.val = ∑ p ∈ S, f p.1.val p.2.val := by
    refine (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl).trans hmap
    ext p; simp [S]
  rw [hS]
  have hsig : ∑ p ∈ S, f p.1.val p.2.val =
      ∑ x ∈ (Finset.range n).sigma (fun i ↦ Finset.Ico (i + 1) n), f x.1 x.2 := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1.val, p.2.val⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ⟨a, b⟩ hp; have hab : a.val < b.val := (Finset.mem_filter.mp hp).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr a.isLt, Finset.mem_Ico.mpr ⟨hab, b.isLt⟩⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Sigma.mk.inj_iff] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext (eq_of_heq h.2))
    · rintro ⟨i, j⟩ hij
      rcases Finset.mem_sigma.mp hij with ⟨hi, hj⟩
      have hi' := Finset.mem_range.mp hi
      rcases Finset.mem_Ico.mp hj with ⟨hij', hj'⟩
      exact ⟨(⟨i, hi'⟩, ⟨j, hj'⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij'⟩, rfl⟩
  exact hsig.trans (Finset.sum_sigma (Finset.range n) (fun i ↦ Finset.Ico (i + 1) n)
    (fun x ↦ f x.1 x.2))

private lemma pairVec_inj_ordered {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (heq : pairVec a₁ b₁ = pairVec a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hp : ({a₁, b₁} : Finset (Fin n)) = {a₂, b₂} := by
    rw [← pivotFinset_pairVec a₁ b₁, ← pivotFinset_pairVec a₂ b₂, heq]
  have ha₁ : a₁ = a₂ ∨ a₁ = b₂ := by
    simpa using (Finset.ext_iff.mp hp a₁).mp (by simp)
  have hb₁ : b₁ = a₂ ∨ b₁ = b₂ := by
    simpa using (Finset.ext_iff.mp hp b₁).mp (by simp)
  rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
  · exact (h₁.ne rfl).elim
  · exact ⟨rfl, rfl⟩
  · exfalso; exact (h₁.trans h₂).ne rfl
  · exact (h₁.ne rfl).elim

theorem sum_pow_dimB_eq_cardBFormula {n t q : ℕ} (hn : 5 ≤ n) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i + 1) n, q ^ dimB n t q i j) =
      cardBFormula n t q := by
  by_cases hn6 : 6 ≤ n
  · have hrange : Finset.range n =
        Finset.range (n - 4) ∪ {n - 4, n - 3, n - 2, n - 1} := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]; omega
    have hdisj : Disjoint (Finset.range (n - 4)) {n - 4, n - 3, n - 2, n - 1} := by
      rw [Finset.disjoint_left]; intro i hi hmem
      rw [Finset.mem_range] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega
    rw [hrange, Finset.sum_union hdisj]
    have hhead : ∑ i ∈ Finset.range (n - 4), ∑ j ∈ Finset.Ico (i + 1) n, q ^ dimB n t q i j =
        ∑ i ∈ Finset.range (n - 4), ∑ j ∈ Finset.Ico (i + 1) n,
          q ^ ((n - i - 2) * t + (n - 1 - j) * t ^ 2) := by
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hi4 : i + 4 ≤ n - 1 := by rw [Finset.mem_range] at hi; omega
      simp [dimB, hi4]
    have ht1 : ∑ j ∈ Finset.Ico (n - 4 + 1) n, q ^ dimB n t q (n - 4) j =
        q ^ (2 * t ^ 2 + 2 * t) + q ^ (t ^ 2 + 2 * t) + q ^ (2 * t) := by
      have hIco : Finset.Ico (n - 4 + 1) n = {n - 3, n - 2, n - 1} := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hIco, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton]
      have hnot4 : ¬ (n - 4) + 4 ≤ n - 1 := by omega
      have hne2 : n - 4 ≠ n - 2 := by omega
      have hne3 : n - 4 ≠ n - 3 := by omega
      have hne32 : n - 2 ≠ n - 3 := by omega
      have hne13 : n - 1 ≠ n - 3 := by omega
      have hne12 : n - 1 ≠ n - 2 := by omega
      simp only [dimB, hnot4, hne2, hne3, hn6, ↓reduceIte, hne32, hne13, hne12, true_or]; ring
    have ht2 : ∑ j ∈ Finset.Ico (n - 3 + 1) n, q ^ dimB n t q (n - 3) j =
        q ^ (2 * t) + q ^ t := by
      have hIco : Finset.Ico (n - 3 + 1) n = {n - 2, n - 1} := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hIco, Finset.sum_insert (by simp; omega), Finset.sum_singleton]
      have hnot4 : ¬ (n - 3) + 4 ≤ n - 1 := by omega
      have hne2 : n - 3 ≠ n - 2 := by omega
      have hne12 : n - 1 ≠ n - 2 := by omega
      simp [dimB, hnot4, hne2, hne12]
    have ht3 : ∑ j ∈ Finset.Ico (n - 2 + 1) n, q ^ dimB n t q (n - 2) j = 1 := by
      have hIco : Finset.Ico (n - 2 + 1) n = {n - 1} := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hIco, Finset.sum_singleton]
      have hnot4 : ¬ (n - 2) + 4 ≤ n - 1 := by omega
      simp [dimB, hnot4]
    have ht4 : ∑ j ∈ Finset.Ico (n - 1 + 1) n, q ^ dimB n t q (n - 1) j = 0 := by
      have hIco : Finset.Ico (n - 1 + 1) n = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hIco, Finset.sum_empty]
    have htail : ∑ i ∈ ({n - 4, n - 3, n - 2, n - 1} : Finset ℕ),
        ∑ j ∈ Finset.Ico (i + 1) n, q ^ dimB n t q i j =
        q ^ (2 * t ^ 2 + 2 * t) + q ^ (t ^ 2 + 2 * t) + 2 * q ^ (2 * t) + q ^ t + 1 := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton, ht1, ht2, ht3, ht4]
      ring
    rw [hhead, htail]; simp [cardBFormula, hn6]; ring
  · have hn5 : n = 5 := by omega
    subst hn5
    have h5 : Finset.range 5 = {0, 1, 2, 3, 4} := by decide
    rw [h5]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h0 : Finset.Ico (0 + 1) 5 = {1, 2, 3, 4} := by decide
    have h1 : Finset.Ico (1 + 1) 5 = {2, 3, 4} := by decide
    have h2 : Finset.Ico (2 + 1) 5 = {3, 4} := by decide
    have h3 : Finset.Ico (3 + 1) 5 = {4} := by decide
    have h4 : Finset.Ico (4 + 1) 5 = ∅ := by decide
    rw [h0, h1, h2, h3, h4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Finset.sum_empty, OfNat.one_ne_ofNat, not_false_eq_true, or_self]
    have hs1 : ∑ j ∈ Finset.Ico 1 5, q ^ (3 * t + (4 - j) * t ^ 2) =
        q ^ (3 * t + 3 * t ^ 2) + q ^ (3 * t + 2 * t ^ 2) + q ^ (3 * t + t ^ 2) + q ^ (3 * t) := by
      rw [show Finset.Ico 1 5 = {1, 2, 3, 4} by decide]
      simp [Finset.sum_insert]; ring
    by_cases ht2 : t = 2
    · subst ht2; simp [dimB, cardBFormula]; ring
    · by_cases hq4 : 4 ≤ q
      · simp [dimB, cardBFormula, ht2, hq4, hs1]; ring
      · simp [dimB, cardBFormula, ht2, hq4, hs1]; ring

theorem exists_isFDRMC_residualDiagramOfVecB (F : Type*) [Field F] [Finite F]
    {n t : ℕ} (hn : 5 ≤ n) (ht : Even t) (ht2 : 2 ≤ t)
    {v : Fin n → Fin 2} (_hv : v ∈ weightTwoVectors n) :
    let _ : Fintype F := Fintype.ofFinite F
    ∀ {i j : Fin n}, i < j → v = pairVec i j →
      ∃ C : Submodule F (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F),
        IsFDRMC F (residualDiagramOfVecB n t v)
          (dimB n t (Fintype.card F) i.val j.val) (2 * t) C := by
  dsimp only
  intro i j hij hveq
  rw [hveq, residualDiagramOfVecB_pairVec hij]
  exact exists_isFDRMC_residualDiagramB F ht ht2 hn hij

private lemma ncard_biUnion_finset_B {α β : Type*} (T : Finset α)
    (S : α → Set β) (hdisj : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (S a) (S b))
    (hfin : ∀ a ∈ T, (S a).Finite) :
    (⋃ a ∈ T, S a).ncard = ∑ a ∈ T, (S a).ncard := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (S a) (⋃ b ∈ T, S b) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦
        hdisj a (Finset.mem_insert_self a T) b (Finset.mem_insert_of_mem hb) fun hab ↦
          ha (hab ▸ hb)
    have hfin_T : (⋃ b ∈ T, S b).Finite :=
      T.finite_toSet.biUnion fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)
    rw [Set.ncard_union_eq hdisj_a (hfin a (Finset.mem_insert_self a T)) hfin_T,
      ih (fun x hx y hy hxy ↦ hdisj x (Finset.mem_insert_of_mem hx) y
        (Finset.mem_insert_of_mem hy) hxy)
        (fun x hx ↦ hfin x (Finset.mem_insert_of_mem hx))]

theorem ncard_codeB_eq {F : Type*} [Field F] [Finite F]
    {n t s c : ℕ} (hn : 5 ≤ n) (_ht : Even t) (ht2 : 2 ≤ t)
    {P : Fin s → Finset (Fin n → Fin 2)} (hP : IsWeightTwoPartition n s c P)
    (M : Fin s → Matrix (Fin t) (Fin (2 * t)) F)
    (D_B : (Fin n → Fin 2) → Set (Matrix (Fin (3 * t)) (Fin (n * t - 2 * t)) F))
    (hD_B_sub : ∀ v ∈ weightTwoVectors n,
      D_B v ⊆ ((residualDiagramOfVecB n t v).matrixSpace F : Set _))
    (hD_B_card : ∀ (i j : Fin n), i < j →
      let _ : Fintype F := Fintype.ofFinite F
      (D_B (pairVec i j)).ncard = Fintype.card F ^ dimB n t (Fintype.card F) i.val j.val) :
    let _ : Fintype F := Fintype.ofFinite F
    (codeB t P M D_B).ncard = cardBFormula n t (Fintype.card F) := by
  classical
  dsimp only
  have hdisj : ∀ (i₁ : Fin s) (v₁ : Fin n → Fin 2) (_hv₁ : v₁ ∈ P i₁)
      (i₂ : Fin s) (v₂ : Fin n → Fin 2) (_hv₂ : v₂ ∈ P i₂), (i₁, v₁) ≠ (i₂, v₂) →
      Disjoint
        (echelonLiftedCode (idVecB n t v₁)
          (combineQuasiPendingMatrix (w := idVecB n t v₁) (M i₁) '' D_B v₁))
        (echelonLiftedCode (idVecB n t v₂)
          (combineQuasiPendingMatrix (w := idVecB n t v₂) (M i₂) '' D_B v₂)) := by
    intro i₁ v₁ hv₁ i₂ v₂ hv₂ hne
    have hvne : v₁ ≠ v₂ := by
      rintro rfl; exact hne (Prod.ext (by
        by_contra hij; exact Finset.disjoint_left.mp (hP.pairwise_disjoint hij) hv₁ hv₂) rfl)
    rw [Set.disjoint_left]; rintro U ⟨A₁, ⟨R₁, hR₁, rfl⟩, rfl⟩ ⟨A₂, ⟨R₂, hR₂, rfl⟩, heq⟩
    have h₁ := identifyingVec_echelonLift (idVecB n t v₁)
      (combineQuasiPendingMatrix_mem_matrixSpace_idVecB (hP.subset i₁ hv₁) (M i₁)
        (hD_B_sub v₁ (hP.subset i₁ hv₁) hR₁))
    have h₂ := identifyingVec_echelonLift (idVecB n t v₂)
      (combineQuasiPendingMatrix_mem_matrixSpace_idVecB (hP.subset i₂ hv₂) (M i₂)
        (hD_B_sub v₂ (hP.subset i₂ hv₂) hR₂))
    rw [← heq] at h₁
    exact hvne (idVecB_injective (by omega) (h₁.symm.trans h₂))
  have hcard_vec (v : Fin n → Fin 2) (hv : v ∈ weightTwoVectors n) :
      (D_B v).ncard = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ pairVec p.1 p.2 = v),
          @Fintype.card F (Fintype.ofFinite F) ^
            dimB n t (@Fintype.card F (Fintype.ofFinite F)) p.1.val p.2.val := by
    obtain ⟨a, b, hab, rfl⟩ := exists_ordered_pairVec_of_mem_weightTwoVectors v hv
    have hflt : Finset.univ.filter (fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ pairVec p.1 p.2 = pairVec a b) = {(a, b)} := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq]
      exact ⟨fun ⟨hxy, heq⟩ ↦ pairVec_inj_ordered hxy hab heq, fun ⟨rfl, rfl⟩ ↦ ⟨hab, rfl⟩⟩
    rw [hflt, Finset.sum_singleton]
    exact hD_B_card a b hab
  have hcard_each : ∀ (i : Fin s) (v : Fin n → Fin 2) (_hv : v ∈ P i),
      (echelonLiftedCode (idVecB n t v)
        (combineQuasiPendingMatrix (w := idVecB n t v) (M i) '' D_B v)).ncard =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ pairVec p.1 p.2 = v),
            @Fintype.card F (Fintype.ofFinite F) ^
              dimB n t (@Fintype.card F (Fintype.ofFinite F)) p.1.val p.2.val := by
    intro i v hv
    have hv2 := hP.subset i hv
    have hwt := binWeight_idVecB (t := t) hv2
    rw [echelonLiftedCode_eq_image_local,
      Set.ncard_image_of_injective _ (echelonLift_injective _),
      Set.ncard_image_of_injective _ (combineQuasiPendingMatrix_injective (by omega) hwt (M i))]
    exact hcard_vec v hv2
  let S_pair := (Finset.univ : Finset (Fin s)).sigma P
  have hcode_eq : codeB t P M D_B =
      ⋃ p ∈ S_pair, echelonLiftedCode (idVecB n t p.2)
        (combineQuasiPendingMatrix (w := idVecB n t p.2) (M p.1) '' D_B p.2) := by
    ext U; rw [mem_codeB_iff_local]
    simp only [Set.mem_iUnion, S_pair, Finset.mem_sigma, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, v, hv, hU⟩ ↦ ⟨⟨i, v⟩, hv, hU⟩, fun ⟨⟨i, v⟩, hv, hU⟩ ↦ ⟨i, v, hv, hU⟩⟩
  rw [hcode_eq, ncard_biUnion_finset_B S_pair
    (fun ⟨i, v⟩ ↦ echelonLiftedCode (idVecB n t v)
      (combineQuasiPendingMatrix (w := idVecB n t v) (M i) '' D_B v))
    (fun ⟨i₁, v₁⟩ h₁ ⟨i₂, v₂⟩ h₂ hne ↦ hdisj i₁ v₁ (Finset.mem_sigma.mp h₁).2 i₂ v₂
      (Finset.mem_sigma.mp h₂).2 fun heq ↦ hne (Sigma.ext (congrArg Prod.fst heq)
        (heq_of_eq (congrArg Prod.snd heq))))
    (fun ⟨i, v⟩ _ ↦ ((Set.toFinite (D_B v)).image _).image _)]
  have hsum_pair : ∑ p ∈ S_pair, (echelonLiftedCode (idVecB n t p.2)
        (combineQuasiPendingMatrix (w := idVecB n t p.2) (M p.1) '' D_B p.2)).ncard =
      ∑ i : Fin s, ∑ v ∈ P i, ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ pairVec p.1 p.2 = v),
          @Fintype.card F (Fintype.ofFinite F) ^
            dimB n t (@Fintype.card F (Fintype.ofFinite F)) p.1.val p.2.val := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    exact hcard_each i v hv
  rw [hsum_pair]
  have hsum_bi : (∑ i : Fin s, ∑ v ∈ P i, ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ pairVec p.1 p.2 = v),
          @Fintype.card F (Fintype.ofFinite F) ^
            dimB n t (@Fintype.card F (Fintype.ofFinite F)) p.1.val p.2.val) =
      ∑ v ∈ Finset.univ.biUnion P, ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ pairVec p.1 p.2 = v),
          @Fintype.card F (Fintype.ofFinite F) ^
            dimB n t (@Fintype.card F (Fintype.ofFinite F)) p.1.val p.2.val :=
    (Finset.sum_biUnion (fun i _ j _ hij ↦ hP.pairwise_disjoint hij)).symm
  rw [hsum_bi, hP.biUnion_eq,
    sum_ordered_pairs_eq_sum_dimB hn
      (fun i j ↦ @Fintype.card F (Fintype.ofFinite F) ^
        dimB n t (@Fintype.card F (Fintype.ofFinite F)) i j),
    sum_pow_dimB_eq_cardBFormula hn]

end Papers.arxiv_2510_27071

