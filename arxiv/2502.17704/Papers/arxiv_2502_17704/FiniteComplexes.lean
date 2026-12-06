module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamal K. Dey, Tao Hou, Dmitriy Morozov,
   "Apex Representatives", arXiv:2502.17704 (v1), https://arxiv.org/abs/2502.17704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17704.ConeFiltration

/-!
# Finite Zigzag `Δ`-Complex Builders and Computable Lazy-Reduction Certificate

Infrastructure for instantiating the theorems of Tamal K. Dey, Tao Hou, and Dmitriy Morozov,
*Apex Representatives* (`arXiv:2502.17704v1`), on concrete finite `1`-dimensional and
`2`-dimensional zigzag `Δ`-complexes over computable fields (such as `ℚ` and `ZMod 2`):

1. **Computable lazy reduction (`lowPivotExec`, `reduceColPairExec`,
   `reduceMatrixPair_eq_of_exec_check`)**: executable `[DecidableEq F]` pivot lookup and column
   pair reduction proved equivalent to `AlgebraicTopology.lowPivot?` and
   `AlgebraicTopology.reduceMatrixPair` whenever earlier pivots are pairwise distinct.
2. **Concrete `1`-dimensional and `2`-dimensional `ZigzagDeltaComplex` builders
   (`mkOneDimSemiSimplicial`, `mkOneDimZigzag`, `mkTwoDimSemiSimplicial`, `mkTwoDimZigzag`)**:
   universe-polymorphic constructors with explicit face evaluation and odd-endpoint zigzag
   inclusions.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_17704

open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial

universe v u

/-! ### 1. Computable Lazy Matrix Reduction Certificate -/

section MatrixExec

/-- Decidable backward search for the largest index `< m` at which `v` is nonzero. -/
@[expose] def lowPivotExecAux {N : ℕ} {F : Type v} [Zero F] [DecidableEq F]
    (v : Fin N → F) : ℕ → Option (Fin N)
  | 0 => none
  | m + 1 =>
      if h : m < N then
        if v ⟨m, h⟩ ≠ 0 then some ⟨m, h⟩ else lowPivotExecAux v m
      else lowPivotExecAux v m

/-- Computable low pivot of `v : Fin N → F` over `[Zero F] [DecidableEq F]`. -/
@[expose] def lowPivotExec {N : ℕ} {F : Type v} [Zero F] [DecidableEq F]
    (v : Fin N → F) : Option (Fin N) :=
  lowPivotExecAux v N

private theorem lowPivotExecAux_spec {N : ℕ} {F : Type v} [Zero F] [DecidableEq F]
    (v : Fin N → F) :
    ∀ m : ℕ,
      (lowPivotExecAux v m = none → ∀ k : Fin N, k.1 < m → v k = 0) ∧
        (∀ i : Fin N, lowPivotExecAux v m = some i →
          i.1 < m ∧ v i ≠ 0 ∧ ∀ k : Fin N, k.1 < m → i < k → v k = 0)
  | 0 => ⟨fun _ k hk ↦ False.elim (Nat.not_lt_zero _ hk),
      fun _ h ↦ by simp [lowPivotExecAux] at h⟩
  | m + 1 => by
      have ih := lowPivotExecAux_spec v m
      rw [lowPivotExecAux]
      split_ifs with hm hnz
      · refine ⟨fun h ↦ by simp at h, fun i hi ↦ ?_⟩
        obtain ⟨rfl⟩ := Option.some.inj hi
        refine ⟨Nat.lt_succ_self m, hnz, fun k hk hik ↦ ?_⟩
        exact False.elim (absurd (Nat.lt_of_le_of_lt hik hk) (lt_irrefl _))
      · have hvm : v ⟨m, hm⟩ = 0 := not_not.mp hnz
        refine ⟨fun hnone k hk ↦ ?_, fun i hi ↦ ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
          · exact ih.1 hnone k hlt
          · convert hvm using 2; exact Fin.ext heq
        · obtain ⟨hi1, hi2, hi3⟩ := ih.2 i hi
          refine ⟨Nat.lt_succ_of_lt hi1, hi2, fun k hk hik ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
          · exact hi3 k hlt hik
          · convert hvm using 2; exact Fin.ext heq
      · refine ⟨fun hnone k hk ↦ ih.1 hnone k (lt_of_lt_of_le k.2 (not_lt.mp hm)),
          fun i hi ↦ ?_⟩
        obtain ⟨hi1, hi2, hi3⟩ := ih.2 i hi
        exact ⟨Nat.lt_succ_of_lt hi1, hi2,
          fun k _ hik ↦ hi3 k (lt_of_lt_of_le k.2 (not_lt.mp hm)) hik⟩

/-- `lowPivotExec v` agrees with `AlgebraicTopology.lowPivot? v`. -/
theorem lowPivotExec_eq_lowPivot? {N : ℕ} {F : Type v} [Zero F] [DecidableEq F]
    (v : Fin N → F) : lowPivotExec v = AlgebraicTopology.lowPivot? v := by
  have hspec := lowPivotExecAux_spec v N
  cases h : lowPivotExec v with
  | none =>
      symm
      rw [AlgebraicTopology.lowPivot?_eq_none_iff]
      ext k
      exact hspec.1 h k k.2
  | some i =>
      symm
      rw [AlgebraicTopology.lowPivot?_eq_some_iff]
      obtain ⟨_, h1, h2⟩ := hspec.2 i h
      exact ⟨h1, fun k hik ↦ h2 k k.2 hik⟩

/-- Decidable search for the first column `< j` with index `< m` and low pivot `some i`. -/
@[expose] def findPivotColExecAux {N : ℕ} {F : Type v} [Zero F] [DecidableEq F]
    (R : Matrix (Fin N) (Fin N) F) (j i : Fin N) : ℕ → Option (Fin N)
  | 0 => none
  | m + 1 =>
      if h : m < N then
        if (⟨m, h⟩ : Fin N) < j ∧ lowPivotExec (R.col ⟨m, h⟩) = some i then some ⟨m, h⟩
        else findPivotColExecAux R j i m
      else findPivotColExecAux R j i m

/-- Computable lookup of the earlier column `< j` of `R` whose low pivot is `some i`. -/
@[expose] def findPivotColExec {N : ℕ} {F : Type v} [Zero F] [DecidableEq F]
    (R : Matrix (Fin N) (Fin N) F) (j i : Fin N) : Option (Fin N) :=
  findPivotColExecAux R j i N

private theorem findPivotColExecAux_spec {N : ℕ} {F : Type v} [Zero F] [DecidableEq F]
    (R : Matrix (Fin N) (Fin N) F) (j i : Fin N) :
    ∀ m : ℕ,
      (findPivotColExecAux R j i m = none →
        ∀ k : Fin N, k.1 < m → k < j → lowPivotExec (R.col k) ≠ some i) ∧
      (∀ k : Fin N, findPivotColExecAux R j i m = some k →
        k < j ∧ lowPivotExec (R.col k) = some i)
  | 0 => ⟨fun _ k hk _ ↦ False.elim (Nat.not_lt_zero _ hk),
      fun _ h ↦ by simp [findPivotColExecAux] at h⟩
  | m + 1 => by
      have ih := findPivotColExecAux_spec R j i m
      rw [findPivotColExecAux]
      split_ifs with hm hcond
      · refine ⟨fun h ↦ by simp at h, fun k hk ↦ ?_⟩
        obtain ⟨rfl⟩ := Option.some.inj hk
        exact hcond
      · refine ⟨fun hnone k hk hkj hpiv ↦ ?_, fun k hk ↦ ih.2 k hk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · exact ih.1 hnone k hlt hkj hpiv
        · obtain rfl : k = ⟨m, hm⟩ := Fin.ext heq
          exact hcond ⟨hkj, hpiv⟩
      · exact ⟨fun hnone k _ ↦ ih.1 hnone k (lt_of_lt_of_le k.2 (not_lt.mp hm)), ih.2⟩

/-- Computable fueled column-pair reduction mirroring `AlgebraicTopology.reduceColPairFuel`. -/
@[expose] def reduceColPairExec {N : ℕ} {F : Type v} [Field F] [DecidableEq F]
    (R V : Matrix (Fin N) (Fin N) F) (j : Fin N) :
    (Fin N → F) → (Fin N → F) → ℕ → (Fin N → F) × (Fin N → F)
  | r, v, 0 => (r, v)
  | r, v, fuel + 1 =>
      match lowPivotExec r with
      | none => (r, v)
      | some i =>
          match findPivotColExec R j i with
          | some k =>
              let c := r i / R i k
              reduceColPairExec R V j (r - c • R.col k) (v - c • V.col k) fuel
          | none => (r, v)

private theorem reduceColPairExec_eq_reduceColPairFuel {N : ℕ} {F : Type v} [Field F]
    [DecidableEq F] (R V : Matrix (Fin N) (Fin N) F) (j : Fin N)
    (huniq : ∀ k₁ k₂ : Fin N, k₁ < j → k₂ < j → ∀ i,
      lowPivot? (R.col k₁) = some i → lowPivot? (R.col k₂) = some i → k₁ = k₂) :
    ∀ (fuel : ℕ) (r v : Fin N → F),
      reduceColPairExec R V j r v fuel = AlgebraicTopology.reduceColPairFuel R V j r v fuel
  | 0, r, v => by rw [reduceColPairExec, AlgebraicTopology.reduceColPairFuel_zero]
  | fuel + 1, r, v => by
      classical
      rw [reduceColPairExec, AlgebraicTopology.reduceColPairFuel_succ, lowPivotExec_eq_lowPivot?]
      cases hr : AlgebraicTopology.lowPivot? r with
      | none => rfl
      | some i =>
          dsimp only
          have hspec := findPivotColExecAux_spec R j i N
          cases hf : findPivotColExec R j i with
          | none =>
              have hnot :
                  ¬ ∃ k : Fin N, k < j ∧ AlgebraicTopology.lowPivot? (R.col k) = some i := by
                rintro ⟨k, hkj, hkp⟩
                rw [← lowPivotExec_eq_lowPivot?] at hkp
                exact hspec.1 hf k k.2 hkj hkp
              rw [dite_eq_right hnot]
          | some k =>
              obtain ⟨hkj, hkp⟩ := hspec.2 k hf
              rw [lowPivotExec_eq_lowPivot?] at hkp
              have hex : ∃ k' : Fin N, k' < j ∧ AlgebraicTopology.lowPivot? (R.col k') = some i :=
                ⟨k, hkj, hkp⟩
              rw [dite_eq_left hex]
              have hk_eq : Classical.choose hex = k :=
                huniq (Classical.choose hex) k (Classical.choose_spec hex).1 hkj i
                  (Classical.choose_spec hex).2 hkp
              rw [hk_eq]
              exact reduceColPairExec_eq_reduceColPairFuel R V j huniq fuel _ _

private theorem reduceColPairExec_congr_lt {N : ℕ} {F : Type v} [Field F] [DecidableEq F]
    (R₁ R₂ V₁ V₂ : Matrix (Fin N) (Fin N) F) (j : Fin N)
    (hR : ∀ k : Fin N, k < j → R₁.col k = R₂.col k)
    (hV : ∀ k : Fin N, k < j → V₁.col k = V₂.col k) :
    ∀ (fuel : ℕ) (r v : Fin N → F),
      reduceColPairExec R₁ V₁ j r v fuel = reduceColPairExec R₂ V₂ j r v fuel
  | 0, _, _ => rfl
  | fuel + 1, r, v => by
      have hfind : ∀ i : Fin N, findPivotColExec R₁ j i = findPivotColExec R₂ j i := fun i ↦ by
        have haux :
            ∀ m : ℕ, findPivotColExecAux R₁ j i m = findPivotColExecAux R₂ j i m := fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ihm =>
              simp only [findPivotColExecAux]
              split_ifs with hm h1 h2 h2
              · rfl
              · exact False.elim (h2 ⟨h1.1, by rw [← hR ⟨m, hm⟩ h1.1]; exact h1.2⟩)
              · exact False.elim (h1 ⟨h2.1, by rw [hR ⟨m, hm⟩ h2.1]; exact h2.2⟩)
              · exact ihm
              · exact ihm
        exact haux N
      rw [reduceColPairExec, reduceColPairExec]
      cases lowPivotExec r with
      | none => rfl
      | some i =>
          dsimp only
          rw [hfind i]
          cases hf : findPivotColExec R₂ j i with
          | none => rfl
          | some k =>
              dsimp only
              have hkj : k < j := ((findPivotColExecAux_spec R₂ j i N).2 k hf).1
              have hRcol := hR k hkj
              have hRentry : R₁ i k = R₂ i k := by
                simpa [Matrix.col_apply] using congrFun hRcol i
              rw [hRcol, hV k hkj, hRentry]
              exact reduceColPairExec_congr_lt R₁ R₂ V₁ V₂ j hR hV fuel _ _

private def blendCols {N : ℕ} {F : Type v} (A B : Matrix (Fin N) (Fin N) F) (q : ℕ) :
    Matrix (Fin N) (Fin N) F :=
  Matrix.of fun i k ↦ if k.1 < q then A i k else B i k

/-- Single-shot certificate theorem reducing `reduceMatrix D = R_exp` and `reduceMatrixV D = V_exp`
to decidable checks that the pivots of `R_exp` are distinct and `reduceColPairExec` reproduces
every column `(R_exp.col j, V_exp.col j)` from `(D.col j, 1.col j)`. -/
theorem reduceMatrixPair_eq_of_exec_check {N : ℕ} {F : Type v} [Field F] [DecidableEq F]
    (D R_exp V_exp : Matrix (Fin N) (Fin N) F)
    (hpiv : ∀ k₁ k₂ : Fin N, k₁ < k₂ → ∀ i : Fin N,
      lowPivotExec (R_exp.col k₁) = some i → lowPivotExec (R_exp.col k₂) = some i → False)
    (hstep : ∀ j : Fin N,
      reduceColPairExec R_exp V_exp j (D.col j) ((1 : Matrix (Fin N) (Fin N) F).col j) N =
        (R_exp.col j, V_exp.col j)) :
    AlgebraicTopology.reduceMatrix D = R_exp ∧
      AlgebraicTopology.reduceMatrixV D = V_exp := by
  have huniq : ∀ k₁ k₂ : Fin N, ∀ i : Fin N,
      lowPivot? (R_exp.col k₁) = some i → lowPivot? (R_exp.col k₂) = some i → k₁ = k₂ := by
    intro k₁ k₂ i h₁ h₂
    rw [← lowPivotExec_eq_lowPivot?] at h₁ h₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact False.elim (hpiv k₁ k₂ hlt i h₁ h₂)
    · rfl
    · exact False.elim (hpiv k₂ k₁ hgt i h₂ h₁)
  have hpref : ∀ q : ℕ, q ≤ N →
      (AlgebraicTopology.reducePrefixPair D q).1 = blendCols R_exp D q ∧
        (AlgebraicTopology.reducePrefixPair D q).2 = blendCols V_exp 1 q := by
    intro q
    induction q with
    | zero =>
        intro _
        rw [AlgebraicTopology.reducePrefixPair_zero]
        constructor <;> ext i k <;> simp [blendCols]
    | succ m ih =>
        intro hmN
        have hm : m < N := hmN
        obtain ⟨ihR, ihV⟩ := ih (Nat.le_of_lt hm)
        rw [AlgebraicTopology.reducePrefixPair_succ_of_lt D hm, ihR, ihV]
        let j₀ : Fin N := ⟨m, hm⟩
        have hRlt : ∀ k : Fin N, k < j₀ → (blendCols R_exp D m).col k = R_exp.col k := by
          intro k hkj
          ext i
          simp [Matrix.col_apply, blendCols, show k.1 < m from hkj]
        have hVlt : ∀ k : Fin N, k < j₀ → (blendCols V_exp 1 m).col k = V_exp.col k := by
          intro k hkj
          ext i
          simp [Matrix.col_apply, blendCols, show k.1 < m from hkj]
        have huniq_m : ∀ k₁ k₂ : Fin N, k₁ < j₀ → k₂ < j₀ → ∀ i,
            lowPivot? ((blendCols R_exp D m).col k₁) = some i →
            lowPivot? ((blendCols R_exp D m).col k₂) = some i → k₁ = k₂ := by
          intro k₁ k₂ hk₁ hk₂ i h₁ h₂
          rw [hRlt k₁ hk₁] at h₁
          rw [hRlt k₂ hk₂] at h₂
          exact huniq k₁ k₂ i h₁ h₂
        have hj₀R : (blendCols R_exp D m).col j₀ = D.col j₀ := by
          ext i
          simp [Matrix.col_apply, blendCols, j₀]
        have hj₀V : (blendCols V_exp 1 m).col j₀ = (1 : Matrix (Fin N) (Fin N) F).col j₀ := by
          ext i
          simp [Matrix.col_apply, blendCols, j₀]
        have hcolpair :
            AlgebraicTopology.reduceColPair (blendCols R_exp D m) (blendCols V_exp 1 m) j₀ =
              (R_exp.col j₀, V_exp.col j₀) := by
          rw [AlgebraicTopology.reduceColPair_def, hj₀R, hj₀V,
            ← reduceColPairExec_eq_reduceColPairFuel _ _ j₀ huniq_m,
            reduceColPairExec_congr_lt _ R_exp _ V_exp j₀ hRlt hVlt]
          exact hstep j₀
        constructor <;> ext i k
        · rw [AlgebraicTopology.reduceStepPair_fst, AlgebraicTopology.reduceStep_apply,
            ← AlgebraicTopology.reduceColPair_fst, hcolpair]
          dsimp only [blendCols, Matrix.of_apply, Matrix.col_apply]
          by_cases hkj : k = j₀
          · subst hkj; simp [j₀]
          · have hk_ne : k.1 ≠ m := fun h ↦ hkj (Fin.ext h)
            have hlt : k.1 < m + 1 ↔ k.1 < m := by omega
            have hkj' : k ≠ ⟨m, hm⟩ := hkj
            simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hkj', hlt]
        · rw [AlgebraicTopology.reduceStepPair_snd_apply, hcolpair]
          dsimp only [blendCols, Matrix.of_apply, Matrix.col_apply]
          by_cases hkj : k = j₀
          · subst hkj; simp [j₀]
          · have hk_ne : k.1 ≠ m := fun h ↦ hkj (Fin.ext h)
            have hlt : k.1 < m + 1 ↔ k.1 < m := by omega
            have hkj' : k ≠ ⟨m, hm⟩ := hkj
            simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hkj', hlt]
  have hN := hpref N le_rfl
  constructor
  · rw [AlgebraicTopology.reduceMatrix_def, ← AlgebraicTopology.reducePrefixPair_fst, hN.1]
    ext i k
    simp [blendCols]
  · rw [AlgebraicTopology.reduceMatrixV_def, AlgebraicTopology.reduceMatrixPair_def, hN.2]
    ext i k
    simp [blendCols]

/-- Sparse computable column vector from index-coefficient pairs. -/
@[expose] def sparseVec {N : ℕ} {F : Type v} [AddCommMonoid F]
    (entries : List (Fin N × F)) (i : Fin N) : F :=
  (entries.filter fun p ↦ p.1 == i).foldl (fun acc p ↦ acc + p.2) 0

/-- Sparse computable `N × N` matrix specified by its column entry lists. -/
@[expose] def sparseColMat {N : ℕ} {F : Type v} [AddCommMonoid F]
    (cols : Fin N → List (Fin N × F)) : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun i j ↦ sparseVec (cols j) i

/-- Extract `lowPivot? (R.col j) = some i` from `R = R_exp` and decidable `lowPivotExec`. -/
theorem lowPivot_col_eq_some_of_exec {N : ℕ} {F : Type v} [Field F] [DecidableEq F]
    {R R_exp : Matrix (Fin N) (Fin N) F} (hR : R = R_exp) {j i : Fin N}
    (hp : lowPivotExec (R_exp.col j) = some i) :
    AlgebraicTopology.lowPivot? (R.col j) = some i := by
  subst hR
  rwa [← lowPivotExec_eq_lowPivot?]

/-- Single-shot certificate proving `coneR K F ord = R_exp ∧ coneV K F ord = V_exp` from a
computable `D_exp` agreement check and elementwise `decide` pivot/column-reduction checks. -/
theorem reduceMatrixPair_eq_of_coneMat_check {K : ZigzagDeltaComplex.{u}} {F : Type v} [Field F]
    [DecidableEq F] {N : ℕ} (ord : ConeFiltrationOrder K N)
    (D_exp R_exp V_exp : Matrix (Fin N) (Fin N) F)
    (hD : ∀ j i : Fin N, coneBoundaryMatrix K F ord i j = D_exp i j)
    (hpiv : ∀ k₁ k₂ : Fin N, k₁ < k₂ → ∀ i : Fin N,
      lowPivotExec (R_exp.col k₁) = some i → lowPivotExec (R_exp.col k₂) = some i → False)
    (hstep : ∀ j i : Fin N,
      (reduceColPairExec R_exp V_exp j (D_exp.col j)
        ((1 : Matrix (Fin N) (Fin N) F).col j) N).1 i = R_exp.col j i ∧
      (reduceColPairExec R_exp V_exp j (D_exp.col j)
        ((1 : Matrix (Fin N) (Fin N) F).col j) N).2 i = V_exp.col j i) :
    coneR K F ord = R_exp ∧ coneV K F ord = V_exp := by
  have hDmat : coneBoundaryMatrix K F ord = D_exp := by
    ext i j; exact hD j i
  rw [coneR_def, coneV_def, hDmat]
  refine reduceMatrixPair_eq_of_exec_check D_exp R_exp V_exp hpiv fun j ↦ ?_
  ext i
  · exact (hstep j i).1
  · exact (hstep j i).2

end MatrixExec

/-! ### 1b. Computable `ℤ × ℕ` Rational Reduction Certificate (`[CharZero F]`) -/

section MatrixExecQ

/-- Interpret `(n, d_pred) : ℤ × ℕ` in a field `F` as `(n : F) / (d_pred + 1)`. -/
@[expose] def qToField {F : Type v} [Field F] (a : ℤ × ℕ) : F :=
  (a.1 : F) / ((a.2 + 1 : ℕ) : F)

/-- Definitional unfolding of `qToField`. -/
theorem qToField_def {F : Type v} [Field F] (a : ℤ × ℕ) :
    qToField (F := F) a = (a.1 : F) / ((a.2 + 1 : ℕ) : F) := rfl

private lemma qDen_ne_zero {F : Type v} [Field F] [CharZero F] (d : ℕ) :
    ((d + 1 : ℕ) : F) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)

/-- Decidable zero test on `ℤ × ℕ`. -/
@[expose] def qIsZero (a : ℤ × ℕ) : Bool := a.1 == 0

/-- Decidable rational equality on `ℤ × ℕ`. -/
@[expose] def qEq (a b : ℤ × ℕ) : Bool :=
  a.1 * ((b.2 : ℤ) + 1) == b.1 * ((a.2 : ℤ) + 1)

/-- Negation on `ℤ × ℕ`. -/
@[expose] def qNeg (a : ℤ × ℕ) : ℤ × ℕ := (-a.1, a.2)

/-- Addition on `ℤ × ℕ` short-circuiting zeros and matching denominators. -/
@[expose] def qAdd (a b : ℤ × ℕ) : ℤ × ℕ :=
  if a.1 == 0 then b
  else if b.1 == 0 then a
  else if a.2 == b.2 then
    let s := a.1 + b.1
    if s == 0 then (0, 0) else (s, a.2)
  else
    let s := a.1 * ((b.2 : ℤ) + 1) + b.1 * ((a.2 : ℤ) + 1)
    if s == 0 then (0, 0) else (s, (a.2 + 1) * (b.2 + 1) - 1)

/-- Subtraction on `ℤ × ℕ`. -/
@[expose] def qSub (a b : ℤ × ℕ) : ℤ × ℕ := qAdd a (qNeg b)

/-- Multiplication on `ℤ × ℕ`. -/
@[expose] def qMul (a b : ℤ × ℕ) : ℤ × ℕ :=
  if a.1 == 0 || b.1 == 0 then (0, 0)
  else (a.1 * b.1, (a.2 + 1) * (b.2 + 1) - 1)

/-- Division on `ℤ × ℕ` (`b.1 = 0` maps to `(0, 0)` matching `x / 0 = 0`). -/
@[expose] def qDiv (a b : ℤ × ℕ) : ℤ × ℕ :=
  if a.1 == 0 || b.1 == 0 then (0, 0)
  else
    let num := if b.1 < 0 then -(a.1 * ((b.2 : ℤ) + 1)) else a.1 * ((b.2 : ℤ) + 1)
    (num, (a.2 + 1) * b.1.natAbs - 1)

theorem qIsZero_iff {F : Type v} [Field F] [CharZero F] (a : ℤ × ℕ) :
    qIsZero a = true ↔ qToField (F := F) a = 0 := by
  simp only [qIsZero, beq_iff_eq, qToField, div_eq_zero_iff]
  constructor
  · intro h; left; simp [h]
  · rintro (h | h)
    · exact Int.cast_eq_zero.mp h
    · exact absurd h (qDen_ne_zero a.2)

theorem qEq_iff {F : Type v} [Field F] [CharZero F] (a b : ℤ × ℕ) :
    qEq a b = true ↔ qToField (F := F) a = qToField b := by
  simp only [qEq, beq_iff_eq, qToField]
  rw [div_eq_div_iff (qDen_ne_zero a.2) (qDen_ne_zero b.2)]
  have hcast : ∀ n : ℕ, (((n + 1 : ℕ) : F)) = (((n : ℤ) + 1 : ℤ) : F) := fun n ↦ by push_cast; rfl
  rw [hcast b.2, hcast a.2]
  norm_cast

private lemma qToField_qNeg {F : Type v} [Field F] (a : ℤ × ℕ) :
    qToField (F := F) (qNeg a) = -qToField a := by
  simp [qNeg, qToField, neg_div]

private lemma qToField_qAdd {F : Type v} [Field F] [CharZero F] (a b : ℤ × ℕ) :
    qToField (F := F) (qAdd a b) = qToField a + qToField b := by
  rw [qAdd]
  by_cases ha : (a.1 == 0) = true
  · have ha0 : a.1 = 0 := beq_iff_eq.mp ha
    simp [qToField, ha0]
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : (b.1 == 0) = true
    · have hb0 : b.1 = 0 := beq_iff_eq.mp hb
      simp [qToField, hb0]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hden : (a.2 == b.2) = true
      · have hden0 : a.2 = b.2 := beq_iff_eq.mp hden
        simp only [hden, ↓reduceIte]
        by_cases hs : (a.1 + b.1 == 0) = true
        · have hs0 : a.1 + b.1 = 0 := beq_iff_eq.mp hs
          simp only [hs, ↓reduceIte, qToField, ← hden0]
          rw [Int.cast_zero, zero_div, ← add_div, ← Int.cast_add, hs0, Int.cast_zero, zero_div]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, qToField, ← hden0]
          rw [← add_div, Int.cast_add]
      · simp only [hden, Bool.false_eq_true, ↓reduceIte]
        by_cases hs : (a.1 * ((b.2 : ℤ) + 1) + b.1 * ((a.2 : ℤ) + 1) == 0) = true
        · have hs0 : a.1 * ((b.2 : ℤ) + 1) + b.1 * ((a.2 : ℤ) + 1) = 0 := beq_iff_eq.mp hs
          simp only [hs, ↓reduceIte, qToField]
          rw [Int.cast_zero, zero_div, div_add_div _ _ (qDen_ne_zero a.2) (qDen_ne_zero b.2)]
          have hnum : (a.1 : F) * ((b.2 + 1 : ℕ) : F) +
              ((a.2 + 1 : ℕ) : F) * (b.1 : F) = 0 := by
            have hc : (a.1 : F) * ((b.2 + 1 : ℕ) : F) + ((a.2 + 1 : ℕ) : F) * (b.1 : F) =
                (((a.1 * ((b.2 : ℤ) + 1) + b.1 * ((a.2 : ℤ) + 1) : ℤ) : F)) := by
              push_cast; ring
            rw [hc, hs0, Int.cast_zero]
          rw [hnum, zero_div]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, qToField]
          have hpos : 0 < (a.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          have hsub : (((a.2 + 1) * (b.2 + 1) - 1 + 1 : ℕ) : F) =
              ((a.2 + 1 : ℕ) : F) * ((b.2 + 1 : ℕ) : F) := by
            rw [Nat.sub_add_cancel hpos, Nat.cast_mul]
          rw [hsub, div_add_div _ _ (qDen_ne_zero a.2) (qDen_ne_zero b.2)]
          congr 1; push_cast; ring

private lemma qToField_qSub {F : Type v} [Field F] [CharZero F] (a b : ℤ × ℕ) :
    qToField (F := F) (qSub a b) = qToField a - qToField b := by
  rw [qSub, qToField_qAdd, qToField_qNeg, sub_eq_add_neg]

private lemma qToField_qMul {F : Type v} [Field F] (a b : ℤ × ℕ) :
    qToField (F := F) (qMul a b) = qToField a * qToField b := by
  rw [qMul]
  split_ifs with hzero
  · simp only [Bool.or_eq_true, beq_iff_eq] at hzero
    rcases hzero with h | h <;> simp [qToField, h]
  · simp only [qToField]
    have hpos : 0 < (a.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hsub : (((a.2 + 1) * (b.2 + 1) - 1 + 1 : ℕ) : F) =
        ((a.2 + 1 : ℕ) : F) * ((b.2 + 1 : ℕ) : F) := by
      rw [Nat.sub_add_cancel hpos, Nat.cast_mul]
    rw [hsub, Int.cast_mul, div_mul_div_comm]

private lemma qToField_qDiv {F : Type v} [Field F] [CharZero F] (a b : ℤ × ℕ) :
    qToField (F := F) (qDiv a b) = qToField a / qToField b := by
  rw [qDiv]
  split_ifs with hzero hneg
  · simp only [Bool.or_eq_true, beq_iff_eq] at hzero
    rcases hzero with h | h <;> simp [qToField, h]
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hzero
    have hbnz : b.1 ≠ 0 := hzero.2
    have hbabs : 0 < b.1.natAbs := Int.natAbs_pos.mpr hbnz
    have hpos : 0 < (a.2 + 1) * b.1.natAbs := Nat.mul_pos (Nat.succ_pos _) hbabs
    have hb_cast : ((b.1.natAbs : ℕ) : F) = -(b.1 : F) := by
      rw [← Int.cast_natCast (R := F), Int.ofNat_natAbs_of_nonpos (le_of_lt hneg), Int.cast_neg]
    have hsub : (((a.2 + 1) * b.1.natAbs - 1 + 1 : ℕ) : F) =
        ((a.2 + 1 : ℕ) : F) * -(b.1 : F) := by
      rw [Nat.sub_add_cancel hpos, Nat.cast_mul, hb_cast]
    simp only [qToField, hsub]
    have ha_ne := qDen_ne_zero (F := F) a.2
    have hb_ne := qDen_ne_zero (F := F) b.2
    have hb1_ne : (b.1 : F) ≠ 0 := Int.cast_ne_zero.mpr hbnz
    field_simp
    push_cast; ring
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hzero
    have hbnz : b.1 ≠ 0 := hzero.2
    have hbabs : 0 < b.1.natAbs := Int.natAbs_pos.mpr hbnz
    have hpos : 0 < (a.2 + 1) * b.1.natAbs := Nat.mul_pos (Nat.succ_pos _) hbabs
    have hb_cast : ((b.1.natAbs : ℕ) : F) = (b.1 : F) := by
      rw [← Int.cast_natCast (R := F), Int.natAbs_of_nonneg (not_lt.mp hneg)]
    have hsub : (((a.2 + 1) * b.1.natAbs - 1 + 1 : ℕ) : F) =
        ((a.2 + 1 : ℕ) : F) * (b.1 : F) := by
      rw [Nat.sub_add_cancel hpos, Nat.cast_mul, hb_cast]
    simp only [qToField, hsub]
    have ha_ne := qDen_ne_zero (F := F) a.2
    have hb_ne := qDen_ne_zero (F := F) b.2
    have hb1_ne : (b.1 : F) ≠ 0 := Int.cast_ne_zero.mpr hbnz
    field_simp
    push_cast; ring

/-- Computable backward pivot scan on a `ℤ × ℕ`-valued vector. -/
@[expose] def lowPivotExecQAux {N : ℕ} (v : Fin N → ℤ × ℕ) : ℕ → Option (Fin N)
  | 0 => none
  | m + 1 =>
      if h : m < N then
        if !(qIsZero (v ⟨m, h⟩)) then some ⟨m, h⟩ else lowPivotExecQAux v m
      else lowPivotExecQAux v m

/-- Computable low pivot on a `ℤ × ℕ`-valued vector. -/
@[expose] def lowPivotExecQ {N : ℕ} (v : Fin N → ℤ × ℕ) : Option (Fin N) :=
  lowPivotExecQAux v N

private lemma lowPivotExecQAux_eq {N : ℕ} {F : Type v} [Field F] [CharZero F] [DecidableEq F]
    (v : Fin N → ℤ × ℕ) : ∀ m : ℕ,
    lowPivotExecQAux v m = lowPivotExecAux (fun i ↦ qToField (F := F) (v i)) m
  | 0 => rfl
  | m + 1 => by
      dsimp only [lowPivotExecQAux, lowPivotExecAux]
      split_ifs with hm hq hf hf
      · rfl
      · exfalso
        have hnz : qIsZero (v ⟨m, hm⟩) = false := Bool.eq_false_iff.mpr (by simpa using hq)
        exact hf (fun h ↦ by simp [(qIsZero_iff (F := F) _).mpr h] at hnz)
      · exfalso
        have hz : qIsZero (v ⟨m, hm⟩) = true := by simpa using hq
        exact hf ((qIsZero_iff (F := F) _).mp hz)
      · exact lowPivotExecQAux_eq v m
      · exact lowPivotExecQAux_eq v m

/-- Sparse `ℤ × ℕ` vector from index-coefficient pairs. -/
@[expose] def sparseVecQ {N : ℕ} (entries : List (Fin N × (ℤ × ℕ))) (i : Fin N) : ℤ × ℕ :=
  (entries.filter fun p ↦ p.1 == i).foldl (fun acc p ↦ qAdd acc p.2) (0, 0)

/-- Sparse `ℤ × ℕ` column-listed `N × N` matrix. -/
@[expose] def sparseColMatQ {N : ℕ}
    (cols : Fin N → List (Fin N × (ℤ × ℕ))) : Fin N → Fin N → ℤ × ℕ :=
  fun i j ↦ sparseVecQ (cols j) i

/-- Interpret a `ℤ × ℕ` matrix over a field `F`. -/
@[expose] def qMatToField {N : ℕ} {F : Type v} [Field F]
    (M : Fin N → Fin N → ℤ × ℕ) : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun i j ↦ qToField (M i j)

/-- Decidable search for the first column `< j` of `R` whose low pivot equals `some i`. -/
@[expose] def findPivotColExecQAux {N : ℕ} (R : Fin N → Fin N → ℤ × ℕ)
    (j i : Fin N) : ℕ → Option (Fin N)
  | 0 => none
  | m + 1 =>
      if h : m < N then
        if (⟨m, h⟩ : Fin N) < j ∧ lowPivotExecQ (fun r ↦ R r ⟨m, h⟩) = some i then some ⟨m, h⟩
        else findPivotColExecQAux R j i m
      else findPivotColExecQAux R j i m

/-- Computable lookup of the earlier column `< j` of `R` whose low pivot equals `some i`. -/
@[expose] def findPivotColExecQ {N : ℕ} (R : Fin N → Fin N → ℤ × ℕ)
    (j i : Fin N) : Option (Fin N) :=
  findPivotColExecQAux R j i N

private lemma findPivotColExecQAux_eq {N : ℕ} {F : Type v} [Field F] [CharZero F] [DecidableEq F]
    (R : Fin N → Fin N → ℤ × ℕ) (j i : Fin N) : ∀ m : ℕ,
    findPivotColExecQAux R j i m = findPivotColExecAux (qMatToField (F := F) R) j i m
  | 0 => rfl
  | m + 1 => by
      dsimp only [findPivotColExecQAux, findPivotColExecAux]
      have hcol : ∀ k : Fin N,
          lowPivotExecQ (fun r ↦ R r k) = lowPivotExec ((qMatToField (F := F) R).col k) :=
        fun k ↦ lowPivotExecQAux_eq (F := F) (fun r ↦ R r k) N
      split_ifs with hm h1 h2 h2
      · rfl
      · exfalso; exact h2 ⟨h1.1, by rw [← hcol ⟨m, hm⟩]; exact h1.2⟩
      · exfalso; exact h1 ⟨h2.1, by rw [hcol ⟨m, hm⟩]; exact h2.2⟩
      · exact findPivotColExecQAux_eq R j i m
      · exact findPivotColExecQAux_eq R j i m

/-- Computable fueled column-pair reduction on `ℤ × ℕ` matrices/vectors. -/
@[expose] def reduceColPairExecQ {N : ℕ} (R V : Fin N → Fin N → ℤ × ℕ) (j : Fin N) :
    (Fin N → ℤ × ℕ) → (Fin N → ℤ × ℕ) → ℕ → (Fin N → ℤ × ℕ) × (Fin N → ℤ × ℕ)
  | r, v, 0 => (r, v)
  | r, v, fuel + 1 =>
      match lowPivotExecQ r with
      | none => (r, v)
      | some i =>
          match findPivotColExecQ R j i with
          | some k =>
              let c := qDiv (r i) (R i k)
              reduceColPairExecQ R V j
                (fun idx ↦ qSub (r idx) (qMul c (R idx k)))
                (fun idx ↦ qSub (v idx) (qMul c (V idx k))) fuel
          | none => (r, v)

private lemma reduceColPairExecQ_spec {N : ℕ} {F : Type v} [Field F] [CharZero F] [DecidableEq F]
    (R V : Fin N → Fin N → ℤ × ℕ) (j : Fin N) :
    ∀ (fuel : ℕ) (r v : Fin N → ℤ × ℕ),
      (∀ idx, qToField (F := F) ((reduceColPairExecQ R V j r v fuel).1 idx) =
        (reduceColPairExec (qMatToField R) (qMatToField V) j
          (fun idx ↦ qToField (r idx)) (fun idx ↦ qToField (v idx)) fuel).1 idx) ∧
      (∀ idx, qToField (F := F) ((reduceColPairExecQ R V j r v fuel).2 idx) =
        (reduceColPairExec (qMatToField R) (qMatToField V) j
          (fun idx ↦ qToField (r idx)) (fun idx ↦ qToField (v idx)) fuel).2 idx)
  | 0, r, v => ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | fuel + 1, r, v => by
      dsimp only [reduceColPairExecQ, reduceColPairExec]
      have hp : lowPivotExecQ r = lowPivotExec (fun idx ↦ qToField (F := F) (r idx)) :=
        lowPivotExecQAux_eq r N
      rw [hp]
      cases lowPivotExec (fun idx ↦ qToField (F := F) (r idx)) with
      | none => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      | some i =>
          dsimp only
          have hf : findPivotColExecQ R j i = findPivotColExec (qMatToField (F := F) R) j i :=
            findPivotColExecQAux_eq R j i N
          rw [hf]
          cases findPivotColExec (qMatToField (F := F) R) j i with
          | none => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
          | some k =>
              dsimp only
              have hsubR : (fun idx ↦ qToField (F := F)
                  (qSub (r idx) (qMul (qDiv (r i) (R i k)) (R idx k)))) =
                  (fun idx ↦ qToField (r idx)) -
                    (qToField (r i) / (qMatToField (F := F) R) i k) •
                      (qMatToField (F := F) R).col k := by
                ext idx
                simp [qToField_qSub, qToField_qMul, qToField_qDiv, qMatToField]
              have hsubV : (fun idx ↦ qToField (F := F)
                  (qSub (v idx) (qMul (qDiv (r i) (R i k)) (V idx k)))) =
                  (fun idx ↦ qToField (v idx)) -
                    (qToField (r i) / (qMatToField (F := F) R) i k) •
                      (qMatToField (F := F) V).col k := by
                ext idx
                simp [qToField_qSub, qToField_qMul, qToField_qDiv, qMatToField]
              have ih := reduceColPairExecQ_spec (F := F) R V j fuel
                (fun idx ↦ qSub (r idx) (qMul (qDiv (r i) (R i k)) (R idx k)))
                (fun idx ↦ qSub (v idx) (qMul (qDiv (r i) (R i k)) (V idx k)))
              rw [hsubR, hsubV] at ih
              exact ih

/-- Read a rational entry of `qMatToField M` via `decide` on `qEq`. -/
theorem qMatToField_apply_eq_of_qEq {N : ℕ} {F : Type v} [Field F] [CharZero F]
    (M : Fin N → Fin N → ℤ × ℕ) {i j : Fin N} (b : ℤ × ℕ)
    (h : qEq (M i j) b = true) : qMatToField (F := F) M i j = qToField b :=
  (qEq_iff (M i j) b).mp h

/-- Read an integer entry of `qMatToField M` via `decide` on `qEq`. -/
theorem qMatToField_apply_eq_int {N : ℕ} {F : Type v} [Field F] [CharZero F]
    (M : Fin N → Fin N → ℤ × ℕ) {i j : Fin N} (z : ℤ)
    (h : qEq (M i j) (z, 0) = true) : qMatToField (F := F) M i j = (z : F) := by
  simpa [qToField] using qMatToField_apply_eq_of_qEq (F := F) M (z, 0) h

/-- Extract `lowPivot? (R.col j) = some i` from `R = qMatToField R_q` and `lowPivotExecQ`. -/
theorem lowPivot_col_eq_some_of_execQ {N : ℕ} {F : Type v} [Field F] [CharZero F]
    {R : Matrix (Fin N) (Fin N) F} {R_q : Fin N → Fin N → ℤ × ℕ}
    (hR : R = qMatToField R_q) {j i : Fin N}
    (hp : lowPivotExecQ (fun r ↦ R_q r j) = some i) :
    AlgebraicTopology.lowPivot? (R.col j) = some i := by
  classical
  refine lowPivot_col_eq_some_of_exec hR ?_
  change lowPivotExecAux (fun r ↦ qToField (F := F) (R_q r j)) N = some i
  rw [← lowPivotExecQAux_eq (F := F) (fun r ↦ R_q r j) N]
  exact hp

/-- Single-shot `decide`-compatible certificate proving
`coneR K F ord = qMatToField R_q ∧ coneV K F ord = qMatToField V_q` over any `[CharZero F]` field
(including `ℚ` under Lean 4's module system where `Rat.add` is opaque). -/
theorem reduceMatrixPair_eq_of_coneMatQ_check {K : ZigzagDeltaComplex.{u}} {F : Type v} [Field F]
    [CharZero F] {N : ℕ} (ord : ConeFiltrationOrder K N)
    (D_q R_q V_q : Fin N → Fin N → ℤ × ℕ)
    (hD : ∀ j i : Fin N, coneBoundaryMatrix K F ord i j = qToField (D_q i j))
    (hpiv : ∀ k₁ k₂ : Fin N, k₁ < k₂ → ∀ i : Fin N,
      lowPivotExecQ (fun r ↦ R_q r k₁) = some i →
      lowPivotExecQ (fun r ↦ R_q r k₂) = some i → False)
    (hstep : ∀ j i : Fin N,
      qEq ((reduceColPairExecQ R_q V_q j (fun r ↦ D_q r j)
        (fun r ↦ if r == j then (1, 0) else (0, 0)) N).1 i) (R_q i j) = true ∧
      qEq ((reduceColPairExecQ R_q V_q j (fun r ↦ D_q r j)
        (fun r ↦ if r == j then (1, 0) else (0, 0)) N).2 i) (V_q i j) = true) :
    coneR K F ord = qMatToField R_q ∧ coneV K F ord = qMatToField V_q := by
  classical
  refine reduceMatrixPair_eq_of_coneMat_check ord (qMatToField D_q) (qMatToField R_q)
    (qMatToField V_q) hD ?_ ?_
  · intro k₁ k₂ hlt i h₁ h₂
    change lowPivotExecAux (fun r ↦ qToField (F := F) (R_q r k₁)) N = some i at h₁
    change lowPivotExecAux (fun r ↦ qToField (F := F) (R_q r k₂)) N = some i at h₂
    rw [← lowPivotExecQAux_eq (F := F) (fun r ↦ R_q r k₁) N] at h₁
    rw [← lowPivotExecQAux_eq (F := F) (fun r ↦ R_q r k₂) N] at h₂
    exact hpiv k₁ k₂ hlt i h₁ h₂
  · intro j i
    have hspec := reduceColPairExecQ_spec (F := F) R_q V_q j N
      (fun r ↦ D_q r j) (fun r ↦ if r == j then (1, 0) else (0, 0))
    have h1col : (fun r ↦ qToField (F := F) (if r == j then (1, 0) else (0, 0))) =
        (1 : Matrix (Fin N) (Fin N) F).col j := by
      ext r
      by_cases hrj : r = j
      · subst hrj; simp [qToField]
      · simp [qToField, beq_false_of_ne hrj, Matrix.one_apply_ne hrj]
    have hDcol : (fun r ↦ qToField (F := F) (D_q r j)) = (qMatToField (F := F) D_q).col j := rfl
    rw [hDcol, h1col] at hspec
    constructor
    · rw [← hspec.1 i]; exact (qEq_iff _ _).mp (hstep j i).1
    · rw [← hspec.2 i]; exact (qEq_iff _ _).mp (hstep j i).2

end MatrixExecQ

/-! ### 2. Finite `1`-Dimensional and `2`-Dimensional `ZigzagDeltaComplex` Builders -/

section FiniteBuilders

private lemma len_le_of_semiHom {a b : ℕ} (f : (⦋a⦌ₛ : SemiSimplexCategory) ⟶ ⦋b⦌ₛ) :
    a ≤ b := by
  have hcard := Fintype.card_le_of_injective _ (SemiSimplexCategory.homEquiv f).injective
  change Fintype.card (Fin (a + 1)) ≤ Fintype.card (Fin (b + 1)) at hcard
  simp only [Fintype.card_fin] at hcard
  omega

/-- Graded simplex type for a finite `2`-dimensional `Δ`-complex with `V` vertices, `E` edges,
and `T` triangles. -/
@[reducible, expose] def twoDimObj (V E T : ℕ) : ℕ → Type u
  | 0 => ULift.{u} (Fin V)
  | 1 => ULift.{u} (Fin E)
  | 2 => ULift.{u} (Fin T)
  | _ + 3 => PEmpty

/-- Morphism action for a finite `2`-dimensional `Δ`-complex. -/
@[expose] def twoDimMap {V E T : ℕ} (src dst : Fin E → Fin V) (f0 f1 f2 : Fin T → Fin E) :
    ∀ {a b : ℕ}, ((⦋b⦌ₛ : SemiSimplexCategory) ⟶ ⦋a⦌ₛ) → twoDimObj.{u} V E T a →
      twoDimObj.{u} V E T b
  | 0, 0, _ => id
  | 0, b + 1, f => False.elim (by have := len_le_of_semiHom f; omega)
  | 1, 0, f => fun e ↦
      ULift.up (if SemiSimplexCategory.homEquiv f 0 = 0 then src e.down else dst e.down)
  | 1, 1, _ => id
  | 1, b + 2, f => False.elim (by have := len_le_of_semiHom f; omega)
  | 2, 0, f => fun t ↦ ULift.up <|
      match (SemiSimplexCategory.homEquiv f 0).1 with
      | 0 => src (f2 t.down)
      | 1 => dst (f2 t.down)
      | _ => dst (f0 t.down)
  | 2, 1, f => fun t ↦ ULift.up <|
      if SemiSimplexCategory.homEquiv f 0 = 1 then f0 t.down
      else if SemiSimplexCategory.homEquiv f 1 = 2 then f1 t.down
      else f2 t.down
  | 2, 2, _ => id
  | 2, b + 3, f => False.elim (by have := len_le_of_semiHom f; omega)
  | _ + 3, _, _ => PEmpty.elim

private lemma twoDimMap_id {V E T : ℕ} (src dst : Fin E → Fin V) (f0 f1 f2 : Fin T → Fin E)
    (a : ℕ) :
    twoDimMap.{u} src dst f0 f1 f2 (𝟙 (⦋a⦌ₛ : SemiSimplexCategory)) = id := by
  rcases a with _ | _ | _ | a <;> first | rfl | (funext x; exact PEmpty.elim x)

private lemma twoDimMap_comp {V E T : ℕ} (src dst : Fin E → Fin V) (f0 f1 f2 : Fin T → Fin E)
    (h01 : ∀ t : Fin T, dst (f1 t) = dst (f0 t))
    (h02 : ∀ t : Fin T, dst (f2 t) = src (f0 t))
    (h12 : ∀ t : Fin T, src (f2 t) = src (f1 t))
    {a b c : ℕ} (g : (⦋c⦌ₛ : SemiSimplexCategory) ⟶ ⦋b⦌ₛ)
    (f : (⦋b⦌ₛ : SemiSimplexCategory) ⟶ ⦋a⦌ₛ) :
    twoDimMap.{u} src dst f0 f1 f2 (g ≫ f) =
      twoDimMap.{u} src dst f0 f1 f2 g ∘ twoDimMap.{u} src dst f0 f1 f2 f := by
  funext x
  have hlt1 : ∀ {m : ℕ} (h : (⦋1⦌ₛ : SemiSimplexCategory) ⟶ ⦋m⦌ₛ),
      SemiSimplexCategory.homEquiv h 0 < SemiSimplexCategory.homEquiv h 1 := fun h ↦
    (SemiSimplexCategory.homEquiv h).strictMono (by decide)
  rcases a with _ | _ | _ | a
  · rcases b with _ | b
    · rcases c with _ | c
      · rfl
      · exfalso; have := len_le_of_semiHom g; omega
    · exfalso; have := len_le_of_semiHom f; omega
  · rcases b with _ | _ | b
    · rcases c with _ | c
      · have hg : SemiSimplexCategory.homEquiv g 0 = 0 := Fin.eq_zero _
        simp [twoDimMap, hg]
      · exfalso; have := len_le_of_semiHom g; omega
    · rcases c with _ | _ | c
      · have hf : f = 𝟙 ⦋1⦌ₛ := SemiSimplexCategory.toSimplexCategory.map_injective
          (SimplexCategory.eq_id_of_mono _)
        subst hf
        simp only [Category.comp_id, twoDimMap]
        rfl
      · rfl
      · exfalso; have := len_le_of_semiHom g; omega
    · exfalso; have := len_le_of_semiHom f; omega
  · rcases b with _ | _ | _ | b
    · rcases c with _ | c
      · have hg : SemiSimplexCategory.homEquiv g 0 = 0 := Fin.eq_zero _
        simp [twoDimMap, hg]
      · exfalso; have := len_le_of_semiHom g; omega
    · rcases c with _ | _ | c
      · have hf_lt := hlt1 f
        simp only [Function.comp_apply, twoDimMap, SemiSimplexCategory.homEquiv_comp,
          RelEmbedding.coe_trans]
        rcases x with ⟨t⟩
        have hg0 : SemiSimplexCategory.homEquiv g 0 = 0 ∨
            SemiSimplexCategory.homEquiv g 0 = 1 := by
          rcases h0 : SemiSimplexCategory.homEquiv g 0 with ⟨v, hv⟩
          match v with
          | 0 => left; rfl
          | 1 => right; rfl
        rcases hg0 with hg0 | hg0 <;> rw [hg0]
        · rcases hf0 : SemiSimplexCategory.homEquiv f 0 with ⟨i0, hi0⟩
          rcases hf1 : SemiSimplexCategory.homEquiv f 1 with ⟨i1, hi1⟩
          rw [hf0, hf1] at hf_lt
          match i0, i1 with
          | 0, 1 => simp [h12 t]
          | 0, 2 => simp [h12 t]
          | 1, 2 => simp [h02 t]
          | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 =>
              exfalso; rw [Fin.lt_def] at hf_lt; dsimp only at hf_lt; omega
        · rcases hf0 : SemiSimplexCategory.homEquiv f 0 with ⟨i0, hi0⟩
          rcases hf1 : SemiSimplexCategory.homEquiv f 1 with ⟨i1, hi1⟩
          rw [hf0, hf1] at hf_lt
          match i0, i1 with
          | 0, 1 => simp
          | 0, 2 => simp [h01 t]
          | 1, 2 => simp
          | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 =>
              exfalso; rw [Fin.lt_def] at hf_lt; dsimp only at hf_lt; omega
      · have hg : g = 𝟙 ⦋1⦌ₛ := SemiSimplexCategory.toSimplexCategory.map_injective
          (SimplexCategory.eq_id_of_mono _)
        subst hg
        simp only [Category.id_comp, Function.comp_apply, twoDimMap]
        rfl
      · exfalso; have := len_le_of_semiHom g; omega
    · rcases c with _ | _ | _ | c
      · have hf : f = 𝟙 ⦋2⦌ₛ := SemiSimplexCategory.toSimplexCategory.map_injective
          (SimplexCategory.eq_id_of_mono _)
        subst hf
        simp only [Category.comp_id, Function.comp_apply, twoDimMap]
        rfl
      · have hf : f = 𝟙 ⦋2⦌ₛ := SemiSimplexCategory.toSimplexCategory.map_injective
          (SimplexCategory.eq_id_of_mono _)
        subst hf
        simp only [Category.comp_id, Function.comp_apply, twoDimMap]
        rfl
      · rfl
      · exfalso; have := len_le_of_semiHom g; omega
    · exfalso; have := len_le_of_semiHom f; omega
  · exact PEmpty.elim x

/-- Finite `2`-dimensional semi-simplicial `Δ`-complex with `V` vertices, `E` directed edges
`src e → dst e`, and `T` triangles with faces `(f0 t, f1 t, f2 t)`. -/
@[reducible, expose] def mkTwoDimSemiSimplicial {V E T : ℕ} (src dst : Fin E → Fin V)
    (f0 f1 f2 : Fin T → Fin E)
    (h01 : ∀ t : Fin T, dst (f1 t) = dst (f0 t))
    (h02 : ∀ t : Fin T, dst (f2 t) = src (f0 t))
    (h12 : ∀ t : Fin T, src (f2 t) = src (f1 t)) : SemiSimplicialSet.{u} where
  obj n := twoDimObj.{u} V E T n.unop.len
  map f := TypeCat.ofHom (twoDimMap.{u} src dst f0 f1 f2 f.unop)
  map_id n := by ext x; exact congrFun (twoDimMap_id src dst f0 f1 f2 n.unop.len) x
  map_comp _ _ := by
    ext x
    exact congrFun (twoDimMap_comp src dst f0 f1 f2 h01 h02 h12 _ _) x

/-- Face evaluation on edges in `mkTwoDimSemiSimplicial`: `face 0 e = dst e` and
`face 1 e = src e`. -/
@[simp] theorem face_mkTwoDim_edge {V E T : ℕ} (src dst : Fin E → Fin V)
    (f0 f1 f2 : Fin T → Fin E)
    (h01 : ∀ t : Fin T, dst (f1 t) = dst (f0 t))
    (h02 : ∀ t : Fin T, dst (f2 t) = src (f0 t))
    (h12 : ∀ t : Fin T, src (f2 t) = src (f1 t))
    (e : Fin E) :
    (SemiSimplicialSet.face (mkTwoDimSemiSimplicial.{u} src dst f0 f1 f2 h01 h02 h12) (n := 0) 0
        (ULift.up e) = ULift.up (dst e)) ∧
      (SemiSimplicialSet.face (mkTwoDimSemiSimplicial.{u} src dst f0 f1 f2 h01 h02 h12) (n := 0) 1
        (ULift.up e) = ULift.up (src e)) := by
  have hd0 : (SemiSimplexCategory.homEquiv (@SemiSimplexCategory.homOfMono ⦋0⦌ₛ ⦋0 + 1⦌ₛ
      (SimplexCategory.δ (0 : Fin 2)) SimplexCategory.instMonoδ).op.unop) 0 = (1 : Fin 2) := rfl
  have hd1 : (SemiSimplexCategory.homEquiv (@SemiSimplexCategory.homOfMono ⦋0⦌ₛ ⦋0 + 1⦌ₛ
      (SimplexCategory.δ (1 : Fin 2)) SimplexCategory.instMonoδ).op.unop) 0 = (0 : Fin 2) := rfl
  constructor <;>
    (rw [SemiSimplicialSet.face_apply]; dsimp only [mkTwoDimSemiSimplicial, twoDimMap])
  · rw [hd0]; rfl
  · rw [hd1]; rfl

/-- Face evaluation on triangles in `mkTwoDimSemiSimplicial`: faces `0, 1, 2` are
`f0 t`, `f1 t`, `f2 t`. -/
@[simp] theorem face_mkTwoDim_tri {V E T : ℕ} (src dst : Fin E → Fin V)
    (f0 f1 f2 : Fin T → Fin E)
    (h01 : ∀ t : Fin T, dst (f1 t) = dst (f0 t))
    (h02 : ∀ t : Fin T, dst (f2 t) = src (f0 t))
    (h12 : ∀ t : Fin T, src (f2 t) = src (f1 t))
    (t : Fin T) :
    (SemiSimplicialSet.face (mkTwoDimSemiSimplicial.{u} src dst f0 f1 f2 h01 h02 h12) (n := 1) 0
        (ULift.up t) = ULift.up (f0 t)) ∧
      (SemiSimplicialSet.face (mkTwoDimSemiSimplicial.{u} src dst f0 f1 f2 h01 h02 h12) (n := 1) 1
        (ULift.up t) = ULift.up (f1 t)) ∧
      (SemiSimplicialSet.face (mkTwoDimSemiSimplicial.{u} src dst f0 f1 f2 h01 h02 h12) (n := 1) 2
        (ULift.up t) = ULift.up (f2 t)) := by
  have h00 : (SemiSimplexCategory.homEquiv (@SemiSimplexCategory.homOfMono ⦋1⦌ₛ ⦋1 + 1⦌ₛ
      (SimplexCategory.δ (0 : Fin 3)) SimplexCategory.instMonoδ).op.unop) 0 = (1 : Fin 3) := rfl
  have h10 : (SemiSimplexCategory.homEquiv (@SemiSimplexCategory.homOfMono ⦋1⦌ₛ ⦋1 + 1⦌ₛ
      (SimplexCategory.δ (1 : Fin 3)) SimplexCategory.instMonoδ).op.unop) 0 = (0 : Fin 3) := rfl
  have h11 : (SemiSimplexCategory.homEquiv (@SemiSimplexCategory.homOfMono ⦋1⦌ₛ ⦋1 + 1⦌ₛ
      (SimplexCategory.δ (1 : Fin 3)) SimplexCategory.instMonoδ).op.unop) 1 = (2 : Fin 3) := rfl
  have h20 : (SemiSimplexCategory.homEquiv (@SemiSimplexCategory.homOfMono ⦋1⦌ₛ ⦋1 + 1⦌ₛ
      (SimplexCategory.δ (2 : Fin 3)) SimplexCategory.instMonoδ).op.unop) 0 = (0 : Fin 3) := rfl
  have h21 : (SemiSimplexCategory.homEquiv (@SemiSimplexCategory.homOfMono ⦋1⦌ₛ ⦋1 + 1⦌ₛ
      (SimplexCategory.δ (2 : Fin 3)) SimplexCategory.instMonoδ).op.unop) 1 = (1 : Fin 3) := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [SemiSimplicialSet.face_apply]; dsimp only [mkTwoDimSemiSimplicial, twoDimMap])
  · rw [h00]; rfl
  · rw [h10, h11]; rfl
  · rw [h20, h21]; rfl

/-- Finite `2`-dimensional `ZigzagDeltaComplex` constructor with odd time endpoints (which
automatically guarantee the even-step inclusions `K_{2i} ⊆ K_{2i±1}`). -/
@[reducible, expose] def mkTwoDimZigzag {V E T : ℕ} (src dst : Fin E → Fin V)
    (f0 f1 f2 : Fin T → Fin E)
    (h01 : ∀ t : Fin T, dst (f1 t) = dst (f0 t))
    (h02 : ∀ t : Fin T, dst (f2 t) = src (f0 t))
    (h12 : ∀ t : Fin T, src (f2 t) = src (f1 t))
    (len : ℕ) (minV maxV : Fin V → ℤ) (minE maxE : Fin E → ℤ) (minT maxT : Fin T → ℤ)
    (h_boundsV : ∀ v : Fin V, 0 ≤ minV v ∧ minV v < maxV v ∧ maxV v ≤ len)
    (h_boundsE : ∀ e : Fin E, 0 ≤ minE e ∧ minE e < maxE e ∧ maxE e ≤ len)
    (h_boundsT : ∀ t : Fin T, 0 ≤ minT t ∧ minT t < maxT t ∧ maxT t ≤ len)
    (h_oddV : ∀ v : Fin V, minV v % 2 = 1 ∧ maxV v % 2 = 1)
    (h_oddE : ∀ e : Fin E, minE e % 2 = 1 ∧ maxE e % 2 = 1)
    (h_oddT : ∀ t : Fin T, minT t % 2 = 1 ∧ maxT t % 2 = 1)
    (h_nestE : ∀ e : Fin E,
      minV (dst e) < minE e ∧ minV (src e) < minE e ∧
      maxE e < maxV (dst e) ∧ maxE e < maxV (src e))
    (h_nestT : ∀ t : Fin T,
      minE (f0 t) < minT t ∧ minE (f1 t) < minT t ∧ minE (f2 t) < minT t ∧
      maxT t < maxE (f0 t) ∧ maxT t < maxE (f1 t) ∧ maxT t < maxE (f2 t)) :
    ZigzagDeltaComplex.{u} where
  complex := mkTwoDimSemiSimplicial.{u} src dst f0 f1 f2 h01 h02 h12
  length := len
  minTime {p} σ := match p, σ with
    | 0, v => minV v.down
    | 1, e => minE e.down
    | 2, t => minT t.down
    | _ + 3, x => PEmpty.elim x
  maxTime {p} σ := match p, σ with
    | 0, v => maxV v.down
    | 1, e => maxE e.down
    | 2, t => maxT t.down
    | _ + 3, x => PEmpty.elim x
  minTime_nonneg {p} σ := by
    rcases p with _ | _ | _ | p
    · exact (h_boundsV σ.down).1
    · exact (h_boundsE σ.down).1
    · exact (h_boundsT σ.down).1
    · exact PEmpty.elim σ
  minTime_lt_maxTime {p} σ := by
    rcases p with _ | _ | _ | p
    · exact (h_boundsV σ.down).2.1
    · exact (h_boundsE σ.down).2.1
    · exact (h_boundsT σ.down).2.1
    · exact PEmpty.elim σ
  maxTime_le_length {p} σ := by
    rcases p with _ | _ | _ | p
    · exact (h_boundsV σ.down).2.2
    · exact (h_boundsE σ.down).2.2
    · exact (h_boundsT σ.down).2.2
    · exact PEmpty.elim σ
  face_minTime_lt {p} i τ := by
    rcases p with _ | _ | p
    · rcases τ with ⟨e⟩
      have hf := face_mkTwoDim_edge.{u} src dst f0 f1 f2 h01 h02 h12 e
      rcases i with ⟨idx, hidx⟩
      interval_cases idx
      · rw [show (⟨0, hidx⟩ : Fin 2) = 0 from rfl, hf.1]; exact (h_nestE e).1
      · rw [show (⟨1, hidx⟩ : Fin 2) = 1 from rfl, hf.2]; exact (h_nestE e).2.1
    · rcases τ with ⟨t⟩
      have hf := face_mkTwoDim_tri.{u} src dst f0 f1 f2 h01 h02 h12 t
      rcases i with ⟨idx, hidx⟩
      interval_cases idx
      · rw [show (⟨0, hidx⟩ : Fin 3) = 0 from rfl, hf.1]; exact (h_nestT t).1
      · rw [show (⟨1, hidx⟩ : Fin 3) = 1 from rfl, hf.2.1]; exact (h_nestT t).2.1
      · rw [show (⟨2, hidx⟩ : Fin 3) = 2 from rfl, hf.2.2]; exact (h_nestT t).2.2.1
    · exact PEmpty.elim τ
  face_maxTime_lt {p} i τ := by
    rcases p with _ | _ | p
    · rcases τ with ⟨e⟩
      have hf := face_mkTwoDim_edge.{u} src dst f0 f1 f2 h01 h02 h12 e
      rcases i with ⟨idx, hidx⟩
      interval_cases idx
      · rw [show (⟨0, hidx⟩ : Fin 2) = 0 from rfl, hf.1]; exact (h_nestE e).2.2.1
      · rw [show (⟨1, hidx⟩ : Fin 2) = 1 from rfl, hf.2]; exact (h_nestE e).2.2.2
    · rcases τ with ⟨t⟩
      have hf := face_mkTwoDim_tri.{u} src dst f0 f1 f2 h01 h02 h12 t
      rcases i with ⟨idx, hidx⟩
      interval_cases idx
      · rw [show (⟨0, hidx⟩ : Fin 3) = 0 from rfl, hf.1]; exact (h_nestT t).2.2.2.1
      · rw [show (⟨1, hidx⟩ : Fin 3) = 1 from rfl, hf.2.1]; exact (h_nestT t).2.2.2.2.1
      · rw [show (⟨2, hidx⟩ : Fin 3) = 2 from rfl, hf.2.2]; exact (h_nestT t).2.2.2.2.2
    · exact PEmpty.elim τ
  even_le_succ {p} σ i _ _ _ hle := by
    rcases p with _ | _ | _ | p
    · have h := (h_oddV σ.down).2; dsimp only at hle ⊢; omega
    · have h := (h_oddE σ.down).2; dsimp only at hle ⊢; omega
    · have h := (h_oddT σ.down).2; dsimp only at hle ⊢; omega
    · exact PEmpty.elim σ
  even_le_pred {p} σ i _ _ hle _ := by
    rcases p with _ | _ | _ | p
    · have h := (h_oddV σ.down).1; dsimp only at hle ⊢; omega
    · have h := (h_oddE σ.down).1; dsimp only at hle ⊢; omega
    · have h := (h_oddT σ.down).1; dsimp only at hle ⊢; omega
    · exact PEmpty.elim σ

/-- Finite `1`-dimensional `ZigzagDeltaComplex` specialization (`T = 0`). -/
@[reducible, expose] def mkOneDimZigzag {V E : ℕ} (src dst : Fin E → Fin V) (len : ℕ)
    (minV maxV : Fin V → ℤ) (minE maxE : Fin E → ℤ)
    (h_boundsV : ∀ v : Fin V, 0 ≤ minV v ∧ minV v < maxV v ∧ maxV v ≤ len)
    (h_boundsE : ∀ e : Fin E, 0 ≤ minE e ∧ minE e < maxE e ∧ maxE e ≤ len)
    (h_oddV : ∀ v : Fin V, minV v % 2 = 1 ∧ maxV v % 2 = 1)
    (h_oddE : ∀ e : Fin E, minE e % 2 = 1 ∧ maxE e % 2 = 1)
    (h_nestE : ∀ e : Fin E,
      minV (dst e) < minE e ∧ minV (src e) < minE e ∧
      maxE e < maxV (dst e) ∧ maxE e < maxV (src e)) :
    ZigzagDeltaComplex.{u} :=
  mkTwoDimZigzag.{u} src dst Fin.elim0 Fin.elim0 Fin.elim0
    (fun t ↦ Fin.elim0 t) (fun t ↦ Fin.elim0 t) (fun t ↦ Fin.elim0 t)
    len minV maxV minE maxE Fin.elim0 Fin.elim0
    h_boundsV h_boundsE (fun t ↦ Fin.elim0 t) h_oddV h_oddE (fun t ↦ Fin.elim0 t)
    h_nestE (fun t ↦ Fin.elim0 t)

/-- Vertex birth time in `mkTwoDimZigzag`. -/
theorem mkTwoDimZigzag_minTime_zero {V E T : ℕ} (src dst : Fin E → Fin V)
    (f0 f1 f2 : Fin T → Fin E)
    (h01 : ∀ t : Fin T, dst (f1 t) = dst (f0 t))
    (h02 : ∀ t : Fin T, dst (f2 t) = src (f0 t))
    (h12 : ∀ t : Fin T, src (f2 t) = src (f1 t))
    (len : ℕ) (minV maxV : Fin V → ℤ) (minE maxE : Fin E → ℤ) (minT maxT : Fin T → ℤ)
    (hbV : ∀ v : Fin V, 0 ≤ minV v ∧ minV v < maxV v ∧ maxV v ≤ len)
    (hbE : ∀ e : Fin E, 0 ≤ minE e ∧ minE e < maxE e ∧ maxE e ≤ len)
    (hbT : ∀ t : Fin T, 0 ≤ minT t ∧ minT t < maxT t ∧ maxT t ≤ len)
    (hoV : ∀ v : Fin V, minV v % 2 = 1 ∧ maxV v % 2 = 1)
    (hoE : ∀ e : Fin E, minE e % 2 = 1 ∧ maxE e % 2 = 1)
    (hoT : ∀ t : Fin T, minT t % 2 = 1 ∧ maxT t % 2 = 1)
    (hnE : ∀ e : Fin E,
      minV (dst e) < minE e ∧ minV (src e) < minE e ∧
      maxE e < maxV (dst e) ∧ maxE e < maxV (src e))
    (hnT : ∀ t : Fin T,
      minE (f0 t) < minT t ∧ minE (f1 t) < minT t ∧ minE (f2 t) < minT t ∧
      maxT t < maxE (f0 t) ∧ maxT t < maxE (f1 t) ∧ maxT t < maxE (f2 t))
    (v : ULift.{u} (Fin V)) :
    (mkTwoDimZigzag.{u} src dst f0 f1 f2 h01 h02 h12 len minV maxV minE maxE minT maxT
      hbV hbE hbT hoV hoE hoT hnE hnT).minTime (p := 0) v = minV v.down := rfl

/-- Vertex death time in `mkTwoDimZigzag`. -/
theorem mkTwoDimZigzag_maxTime_zero {V E T : ℕ} (src dst : Fin E → Fin V)
    (f0 f1 f2 : Fin T → Fin E)
    (h01 : ∀ t : Fin T, dst (f1 t) = dst (f0 t))
    (h02 : ∀ t : Fin T, dst (f2 t) = src (f0 t))
    (h12 : ∀ t : Fin T, src (f2 t) = src (f1 t))
    (len : ℕ) (minV maxV : Fin V → ℤ) (minE maxE : Fin E → ℤ) (minT maxT : Fin T → ℤ)
    (hbV : ∀ v : Fin V, 0 ≤ minV v ∧ minV v < maxV v ∧ maxV v ≤ len)
    (hbE : ∀ e : Fin E, 0 ≤ minE e ∧ minE e < maxE e ∧ maxE e ≤ len)
    (hbT : ∀ t : Fin T, 0 ≤ minT t ∧ minT t < maxT t ∧ maxT t ≤ len)
    (hoV : ∀ v : Fin V, minV v % 2 = 1 ∧ maxV v % 2 = 1)
    (hoE : ∀ e : Fin E, minE e % 2 = 1 ∧ maxE e % 2 = 1)
    (hoT : ∀ t : Fin T, minT t % 2 = 1 ∧ maxT t % 2 = 1)
    (hnE : ∀ e : Fin E,
      minV (dst e) < minE e ∧ minV (src e) < minE e ∧
      maxE e < maxV (dst e) ∧ maxE e < maxV (src e))
    (hnT : ∀ t : Fin T,
      minE (f0 t) < minT t ∧ minE (f1 t) < minT t ∧ minE (f2 t) < minT t ∧
      maxT t < maxE (f0 t) ∧ maxT t < maxE (f1 t) ∧ maxT t < maxE (f2 t))
    (v : ULift.{u} (Fin V)) :
    (mkTwoDimZigzag.{u} src dst f0 f1 f2 h01 h02 h12 len minV maxV minE maxE minT maxT
      hbV hbE hbT hoV hoE hoT hnE hnT).maxTime (p := 0) v = maxV v.down := rfl

/-- Edge birth time in `mkTwoDimZigzag`. -/
theorem mkTwoDimZigzag_minTime_one {V E T : ℕ} (src dst : Fin E → Fin V)
    (f0 f1 f2 : Fin T → Fin E)
    (h01 : ∀ t : Fin T, dst (f1 t) = dst (f0 t))
    (h02 : ∀ t : Fin T, dst (f2 t) = src (f0 t))
    (h12 : ∀ t : Fin T, src (f2 t) = src (f1 t))
    (len : ℕ) (minV maxV : Fin V → ℤ) (minE maxE : Fin E → ℤ) (minT maxT : Fin T → ℤ)
    (hbV : ∀ v : Fin V, 0 ≤ minV v ∧ minV v < maxV v ∧ maxV v ≤ len)
    (hbE : ∀ e : Fin E, 0 ≤ minE e ∧ minE e < maxE e ∧ maxE e ≤ len)
    (hbT : ∀ t : Fin T, 0 ≤ minT t ∧ minT t < maxT t ∧ maxT t ≤ len)
    (hoV : ∀ v : Fin V, minV v % 2 = 1 ∧ maxV v % 2 = 1)
    (hoE : ∀ e : Fin E, minE e % 2 = 1 ∧ maxE e % 2 = 1)
    (hoT : ∀ t : Fin T, minT t % 2 = 1 ∧ maxT t % 2 = 1)
    (hnE : ∀ e : Fin E,
      minV (dst e) < minE e ∧ minV (src e) < minE e ∧
      maxE e < maxV (dst e) ∧ maxE e < maxV (src e))
    (hnT : ∀ t : Fin T,
      minE (f0 t) < minT t ∧ minE (f1 t) < minT t ∧ minE (f2 t) < minT t ∧
      maxT t < maxE (f0 t) ∧ maxT t < maxE (f1 t) ∧ maxT t < maxE (f2 t))
    (e : ULift.{u} (Fin E)) :
    (mkTwoDimZigzag.{u} src dst f0 f1 f2 h01 h02 h12 len minV maxV minE maxE minT maxT
      hbV hbE hbT hoV hoE hoT hnE hnT).minTime (p := 1) e = minE e.down := rfl

/-- Edge death time in `mkTwoDimZigzag`. -/
theorem mkTwoDimZigzag_maxTime_one {V E T : ℕ} (src dst : Fin E → Fin V)
    (f0 f1 f2 : Fin T → Fin E)
    (h01 : ∀ t : Fin T, dst (f1 t) = dst (f0 t))
    (h02 : ∀ t : Fin T, dst (f2 t) = src (f0 t))
    (h12 : ∀ t : Fin T, src (f2 t) = src (f1 t))
    (len : ℕ) (minV maxV : Fin V → ℤ) (minE maxE : Fin E → ℤ) (minT maxT : Fin T → ℤ)
    (hbV : ∀ v : Fin V, 0 ≤ minV v ∧ minV v < maxV v ∧ maxV v ≤ len)
    (hbE : ∀ e : Fin E, 0 ≤ minE e ∧ minE e < maxE e ∧ maxE e ≤ len)
    (hbT : ∀ t : Fin T, 0 ≤ minT t ∧ minT t < maxT t ∧ maxT t ≤ len)
    (hoV : ∀ v : Fin V, minV v % 2 = 1 ∧ maxV v % 2 = 1)
    (hoE : ∀ e : Fin E, minE e % 2 = 1 ∧ maxE e % 2 = 1)
    (hoT : ∀ t : Fin T, minT t % 2 = 1 ∧ maxT t % 2 = 1)
    (hnE : ∀ e : Fin E,
      minV (dst e) < minE e ∧ minV (src e) < minE e ∧
      maxE e < maxV (dst e) ∧ maxE e < maxV (src e))
    (hnT : ∀ t : Fin T,
      minE (f0 t) < minT t ∧ minE (f1 t) < minT t ∧ minE (f2 t) < minT t ∧
      maxT t < maxE (f0 t) ∧ maxT t < maxE (f1 t) ∧ maxT t < maxE (f2 t))
    (e : ULift.{u} (Fin E)) :
    (mkTwoDimZigzag.{u} src dst f0 f1 f2 h01 h02 h12 len minV maxV minE maxE minT maxT
      hbV hbE hbT hoV hoE hoT hnE hnT).maxTime (p := 1) e = maxE e.down := rfl

/-- Additivity of `coneChainToVec` coordinatewise. -/
theorem coneChainToVec_add {K : ZigzagDeltaComplex.{u}} {F : Type v} [Ring F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) {p : ℕ} (c₁ c₂ : ConeChain K F p) (i : Fin N) :
    coneChainToVec ord (c₁ + c₂) i = coneChainToVec ord c₁ i + coneChainToVec ord c₂ i := by
  rw [coneChainToVec_def ord, coneChainToVec_def ord, coneChainToVec_def ord]
  split_ifs <;> simp

/-- Subtraction compatibility of `coneChainToVec` coordinatewise. -/
theorem coneChainToVec_sub {K : ZigzagDeltaComplex.{u}} {F : Type v} [Ring F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) {p : ℕ} (c₁ c₂ : ConeChain K F p) (i : Fin N) :
    coneChainToVec ord (c₁ - c₂) i = coneChainToVec ord c₁ i - coneChainToVec ord c₂ i := by
  rw [coneChainToVec_def ord, coneChainToVec_def ord, coneChainToVec_def ord]
  split_ifs <;> simp

/-- Negation compatibility of `coneChainToVec` coordinatewise. -/
theorem coneChainToVec_neg {K : ZigzagDeltaComplex.{u}} {F : Type v} [Ring F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) {p : ℕ} (c : ConeChain K F p) (i : Fin N) :
    coneChainToVec ord (-c) i = -coneChainToVec ord c i := by
  rw [coneChainToVec_def ord, coneChainToVec_def ord]
  split_ifs <;> simp

/-- Scalar multiplication compatibility of `coneChainToVec` coordinatewise. -/
theorem coneChainToVec_smul {K : ZigzagDeltaComplex.{u}} {F : Type v} [Ring F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) {p : ℕ} (a : F) (c : ConeChain K F p) (i : Fin N) :
    coneChainToVec ord (a • c) i = a * coneChainToVec ord c i := by
  rw [coneChainToVec_def ord, coneChainToVec_def ord]
  split_ifs <;> simp

/-- Evaluation of `coneChainToVec` on a single cell `Finsupp.single x r`. -/
theorem coneChainToVec_single {K : ZigzagDeltaComplex.{u}} {F : Type v} [Ring F] {N : ℕ}
    (ord : ConeFiltrationOrder K N) {p : ℕ} (x : ConeSimplex K p) (r : F) (i : Fin N) :
    coneChainToVec ord (Finsupp.single x r : ConeChain K F p) i =
      if i = ord.equiv.symm ⟨p, x⟩ then r else 0 := by
  by_cases hik : i = ord.equiv.symm ⟨p, x⟩
  · subst hik
    rw [coneChainToVec_apply_eq ord _ (ord.equiv.apply_symm_apply ⟨p, x⟩),
      Finsupp.single_eq_same, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hik, coneChainToVec_def]
    split_ifs with hp
    · have hne : (hp ▸ (ord.equiv i).2) ≠ x := fun heq ↦ hik <| ord.equiv.injective <| by
        rw [ord.equiv.apply_symm_apply ⟨p, x⟩]
        cases hp
        exact Sigma.ext rfl (heq_of_eq heq)
      exact Finsupp.single_eq_of_ne hne
    · rfl

/-- Construct a `ConeFiltrationOrder` from explicit finite arrays checked by `decide`. -/
@[expose] def mkConeFiltrationOrder {K : ZigzagDeltaComplex.{u}} {N : ℕ}
    (toFun : Fin N → Σ p : ℕ, ConeSimplex K p)
    (invFun : (Σ p : ℕ, ConeSimplex K p) → Fin N)
    (left_inv : ∀ i : Fin N, invFun (toFun i) = i)
    (right_inv : ∀ x : Σ p : ℕ, ConeSimplex K p, toFun (invFun x) = x)
    (isConeArr : Fin N → Bool) (minArr maxArr : Fin N → ℤ)
    (hisCone : ∀ i : Fin N, (toFun i).2.isCone = isConeArr i)
    (hmin : ∀ i : Fin N, ∀ {p : ℕ} {σ : K.Simplex p},
      toFun i = ⟨p, .base σ⟩ → K.minTime σ = minArr i)
    (hmax : ∀ i : Fin N, ∀ {p : ℕ} {τ : K.Simplex p},
      toFun i = ⟨p + 1, .cone τ⟩ → K.maxTime τ = maxArr i)
    (h1 : ∀ i j : Fin N, isConeArr i = false → isConeArr j = true → i < j)
    (h2 : ∀ i j : Fin N, isConeArr i = false → isConeArr j = false →
      minArr i < minArr j → i < j)
    (h3 : ∀ i j : Fin N, isConeArr i = true → isConeArr j = true →
      maxArr j < maxArr i → i < j) :
    ConeFiltrationOrder K N where
  equiv := ⟨toFun, invFun, left_inv, right_inv⟩
  base_lt_cone i j hi hj := by
    change (toFun i).2.isCone = false at hi
    change (toFun j).2.isCone = true at hj
    rw [hisCone i] at hi
    rw [hisCone j] at hj
    exact h1 i j hi hj
  base_minTime_lt i j {_ _} {_ _} hi hj hlt := by
    change toFun i = _ at hi
    change toFun j = _ at hj
    have hc₁ : isConeArr i = false := by
      rw [← hisCone i, hi]; exact ConeSimplex.isCone_base _
    have hc₂ : isConeArr j = false := by
      rw [← hisCone j, hj]; exact ConeSimplex.isCone_base _
    rw [hmin i hi, hmin j hj] at hlt
    exact h2 i j hc₁ hc₂ hlt
  cone_maxTime_lt i j {_ _} {_ _} hi hj hlt := by
    change toFun i = _ at hi
    change toFun j = _ at hj
    have hc₁ : isConeArr i = true := by
      rw [← hisCone i, hi]; exact ConeSimplex.isCone_cone _
    have hc₂ : isConeArr j = true := by
      rw [← hisCone j, hj]; exact ConeSimplex.isCone_cone _
    rw [hmax i hi, hmax j hj] at hlt
    exact h3 i j hc₁ hc₂ hlt

/-- Vector form of `coneBoundaryMatrix` at degree `q + 1`, avoiding unfolding the opaque
`coneBoundaryMatrix` definition across module boundaries. -/
theorem coneBoundaryMatrix_apply_succ_vec {K : ZigzagDeltaComplex.{u}} {F : Type v} [Ring F]
    {N : ℕ} (ord : ConeFiltrationOrder K N) {i j : Fin N} {q : ℕ} {c : ConeSimplex K (q + 1)}
    (hj : ord.equiv j = ⟨q + 1, c⟩) :
    coneBoundaryMatrix K F ord i j =
      coneChainToVec ord (coneBoundary K F q (Finsupp.single c 1)) i := by
  rcases hi : ord.equiv i with ⟨p, b⟩
  by_cases hpq : p = q
  · subst hpq
    rw [coneBoundaryMatrix_apply_succ_eq K F ord hi hj, coneChainToVec_apply_eq ord _ hi]
  · rw [coneBoundaryMatrix_apply_succ_ne K F ord hi hj hpq,
      coneChainToVec_apply_of_ne ord _ (by rw [hi]; exact hpq)]

/-- Edge boundary formula in `mkTwoDimSemiSimplicial`. -/
theorem boundary_twoDim_edge {V E T : ℕ} {F : Type v} [Ring F]
    (src dst : Fin E → Fin V) (f0 f1 f2 : Fin T → Fin E)
    (h01 : ∀ t : Fin T, dst (f1 t) = dst (f0 t))
    (h02 : ∀ t : Fin T, dst (f2 t) = src (f0 t))
    (h12 : ∀ t : Fin T, src (f2 t) = src (f1 t))
    (e : Fin E) :
    SemiSimplicialSet.boundary
      (mkTwoDimSemiSimplicial.{u} src dst f0 f1 f2 h01 h02 h12) F 0
      (Finsupp.single (ULift.up.{u} e) 1) =
      Finsupp.single (ULift.up.{u} (dst e)) (1 : F) -
        Finsupp.single (ULift.up.{u} (src e)) 1 := by
  rw [SemiSimplicialSet.boundary_single_one, Fin.sum_univ_two]
  have hf := face_mkTwoDim_edge.{u} src dst f0 f1 f2 h01 h02 h12 e
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, hf.1, hf.2]
  abel

/-- Triangle boundary formula in `mkTwoDimSemiSimplicial`. -/
theorem boundary_twoDim_tri {V E T : ℕ} {F : Type v} [Ring F]
    (src dst : Fin E → Fin V) (f0 f1 f2 : Fin T → Fin E)
    (h01 : ∀ t : Fin T, dst (f1 t) = dst (f0 t))
    (h02 : ∀ t : Fin T, dst (f2 t) = src (f0 t))
    (h12 : ∀ t : Fin T, src (f2 t) = src (f1 t))
    (t : Fin T) :
    SemiSimplicialSet.boundary
      (mkTwoDimSemiSimplicial.{u} src dst f0 f1 f2 h01 h02 h12) F 1
      (Finsupp.single (ULift.up.{u} t) 1) =
      Finsupp.single (ULift.up.{u} (f0 t)) (1 : F) -
        Finsupp.single (ULift.up.{u} (f1 t)) 1 +
        Finsupp.single (ULift.up.{u} (f2 t)) 1 := by
  rw [SemiSimplicialSet.boundary_single_one, Fin.sum_univ_three]
  have hf := face_mkTwoDim_tri.{u} src dst f0 f1 f2 h01 h02 h12 t
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Fin.val_two, pow_two, neg_mul, one_mul, neg_neg, hf.1, hf.2.1, hf.2.2]
  abel

/-- Edge boundary formula in a `1`-dimensional `mkOneDimZigzag` complex (`T = 0`). -/
theorem boundary_oneDim_edge {V E : ℕ} {F : Type v} [Ring F]
    (src dst : Fin E → Fin V) (e : Fin E) :
    SemiSimplicialSet.boundary
      (mkTwoDimSemiSimplicial.{u} src dst Fin.elim0 Fin.elim0 Fin.elim0
        (fun t ↦ Fin.elim0 t) (fun t ↦ Fin.elim0 t) (fun t ↦ Fin.elim0 t)) F 0
      (Finsupp.single (ULift.up.{u} e) 1) =
      Finsupp.single (ULift.up.{u} (dst e)) (1 : F) -
        Finsupp.single (ULift.up.{u} (src e)) 1 :=
  boundary_twoDim_edge.{v, u} src dst Fin.elim0 Fin.elim0 Fin.elim0
    (fun t ↦ Fin.elim0 t) (fun t ↦ Fin.elim0 t) (fun t ↦ Fin.elim0 t) e

private lemma qToField_eq_of_int {F : Type v} [Field F] [CharZero F] {q : ℤ × ℕ} {z : ℤ}
    (h : qEq q (z, 0) = true) : (z : F) = qToField q := by
  have h1 := ((qEq_iff (F := F) q (z, 0)).mp h).symm
  simpa [qToField] using h1

/-- Column check for a `0`-cell in `coneBoundaryMatrix` against `D_q`. -/
theorem coneBoundaryMatrix_twoDim_zero_q {K : ZigzagDeltaComplex.{u}} {F : Type v} [Field F]
    [CharZero F] {N : ℕ} (ord : ConeFiltrationOrder K N) (D_q : Fin N → Fin N → ℤ × ℕ)
    {j : Fin N} {c : ConeSimplex K 0} (hj : ord.equiv j = ⟨0, c⟩)
    (h : ∀ i : Fin N, qEq (D_q i j) (0, 0) = true) :
    ∀ i : Fin N, coneBoundaryMatrix K F ord i j = qToField (D_q i j) := fun i ↦ by
  rw [coneBoundaryMatrix_apply_zero K F ord hj, ← Int.cast_zero (R := F)]
  exact qToField_eq_of_int (h i)

/-- Column check for a `1`-cone cell `v̂` in `coneBoundaryMatrix` against `D_q`. -/
theorem coneBoundaryMatrix_twoDim_cone_vert_q {K : ZigzagDeltaComplex.{u}} {F : Type v} [Field F]
    [CharZero F] {N : ℕ} (ord : ConeFiltrationOrder K N) (D_q : Fin N → Fin N → ℤ × ℕ)
    {j iBase : Fin N} {v : K.Simplex 0}
    (hj : ord.equiv j = ⟨1, .cone v⟩) (hBase : ord.equiv iBase = ⟨0, .base v⟩)
    (h : ∀ i : Fin N, qEq (D_q i j) (if i = iBase then 1 else 0, 0) = true) :
    ∀ i : Fin N, coneBoundaryMatrix K F ord i j = qToField (D_q i j) := fun i ↦ by
  have hiB : ord.equiv.symm ⟨0, .base v⟩ = iBase := ord.equiv.symm_apply_eq.mpr hBase.symm
  rw [coneBoundaryMatrix_apply_succ_vec ord hj, coneBoundary_single_one,
    coneBoundaryCell_cone_zero, coneChainToVec_single, hiB]
  rw [← qToField_eq_of_int (h i)]
  split_ifs <;> simp

/-- Column check for a base edge `e` in `coneBoundaryMatrix` against `D_q`. -/
theorem coneBoundaryMatrix_twoDim_base_edge_q {K : ZigzagDeltaComplex.{u}} {F : Type v} [Field F]
    [CharZero F] {N : ℕ} (ord : ConeFiltrationOrder K N) (D_q : Fin N → Fin N → ℤ × ℕ)
    {j iDst iSrc : Fin N} {e : K.Simplex 1} {vDst vSrc : K.Simplex 0}
    (hj : ord.equiv j = ⟨1, .base e⟩)
    (hdst : ord.equiv iDst = ⟨0, .base vDst⟩)
    (hsrc : ord.equiv iSrc = ⟨0, .base vSrc⟩)
    (hbd : SemiSimplicialSet.boundary K.complex F 0 (Finsupp.single e 1) =
      Finsupp.single vDst 1 - Finsupp.single vSrc 1)
    (h : ∀ i : Fin N, qEq (D_q i j)
      ((if i = iDst then 1 else 0) - (if i = iSrc then 1 else 0), 0) = true) :
    ∀ i : Fin N, coneBoundaryMatrix K F ord i j = qToField (D_q i j) := fun i ↦ by
  have hiD : ord.equiv.symm ⟨0, .base vDst⟩ = iDst := ord.equiv.symm_apply_eq.mpr hdst.symm
  have hiS : ord.equiv.symm ⟨0, .base vSrc⟩ = iSrc := ord.equiv.symm_apply_eq.mpr hsrc.symm
  rw [coneBoundaryMatrix_apply_succ_vec ord hj, coneBoundary_single_one, coneBoundaryCell_base]
  change coneChainToVec ord (coneBaseIn K F 0
    (SemiSimplicialSet.boundary K.complex F 0 (Finsupp.single e 1))) i = _
  rw [hbd, map_sub, coneBaseIn_single, coneBaseIn_single, coneChainToVec_sub,
    coneChainToVec_single, coneChainToVec_single, hiD, hiS]
  rw [← qToField_eq_of_int (h i)]
  split_ifs <;> simp

/-- Column check for a base triangle `t` in `coneBoundaryMatrix` against `D_q`. -/
theorem coneBoundaryMatrix_twoDim_base_tri_q {K : ZigzagDeltaComplex.{u}} {F : Type v} [Field F]
    [CharZero F] {N : ℕ} (ord : ConeFiltrationOrder K N) (D_q : Fin N → Fin N → ℤ × ℕ)
    {j i0 i1 i2 : Fin N} {t : K.Simplex 2} {e0 e1 e2 : K.Simplex 1}
    (hj : ord.equiv j = ⟨2, .base t⟩)
    (hf0 : ord.equiv i0 = ⟨1, .base e0⟩)
    (hf1 : ord.equiv i1 = ⟨1, .base e1⟩)
    (hf2 : ord.equiv i2 = ⟨1, .base e2⟩)
    (hbd : SemiSimplicialSet.boundary K.complex F 1 (Finsupp.single t 1) =
      Finsupp.single e0 1 - Finsupp.single e1 1 + Finsupp.single e2 1)
    (h : ∀ i : Fin N, qEq (D_q i j)
      ((if i = i0 then 1 else 0) - (if i = i1 then 1 else 0) +
        (if i = i2 then 1 else 0), 0) = true) :
    ∀ i : Fin N, coneBoundaryMatrix K F ord i j = qToField (D_q i j) := fun i ↦ by
  have hi0 : ord.equiv.symm ⟨1, .base e0⟩ = i0 := ord.equiv.symm_apply_eq.mpr hf0.symm
  have hi1 : ord.equiv.symm ⟨1, .base e1⟩ = i1 := ord.equiv.symm_apply_eq.mpr hf1.symm
  have hi2 : ord.equiv.symm ⟨1, .base e2⟩ = i2 := ord.equiv.symm_apply_eq.mpr hf2.symm
  rw [coneBoundaryMatrix_apply_succ_vec ord hj, coneBoundary_single_one, coneBoundaryCell_base]
  change coneChainToVec ord (coneBaseIn K F 1
    (SemiSimplicialSet.boundary K.complex F 1 (Finsupp.single t 1))) i = _
  rw [hbd, map_add, map_sub, coneBaseIn_single, coneBaseIn_single, coneBaseIn_single,
    coneChainToVec_add, coneChainToVec_sub, coneChainToVec_single, coneChainToVec_single,
    coneChainToVec_single, hi0, hi1, hi2]
  rw [← qToField_eq_of_int (h i)]
  split_ifs <;> norm_num

/-- Column check for a `2`-cone cell `ê` in `coneBoundaryMatrix` against `D_q`. -/
theorem coneBoundaryMatrix_twoDim_cone_edge_q {K : ZigzagDeltaComplex.{u}} {F : Type v} [Field F]
    [CharZero F] {N : ℕ} (ord : ConeFiltrationOrder K N) (D_q : Fin N → Fin N → ℤ × ℕ)
    {j iBase iDst iSrc : Fin N} {e : K.Simplex 1} {vDst vSrc : K.Simplex 0}
    (hj : ord.equiv j = ⟨2, .cone e⟩)
    (hBase : ord.equiv iBase = ⟨1, .base e⟩)
    (hdst : ord.equiv iDst = ⟨1, .cone vDst⟩)
    (hsrc : ord.equiv iSrc = ⟨1, .cone vSrc⟩)
    (hbd : SemiSimplicialSet.boundary K.complex F 0 (Finsupp.single e 1) =
      Finsupp.single vDst 1 - Finsupp.single vSrc 1)
    (h : ∀ i : Fin N, qEq (D_q i j)
      ((if i = iBase then 1 else 0) -
        ((if i = iDst then 1 else 0) - (if i = iSrc then 1 else 0)), 0) = true) :
    ∀ i : Fin N, coneBoundaryMatrix K F ord i j = qToField (D_q i j) := fun i ↦ by
  have hiB : ord.equiv.symm ⟨0 + 1, .base e⟩ = iBase := ord.equiv.symm_apply_eq.mpr hBase.symm
  have hiD : ord.equiv.symm ⟨0 + 1, .cone vDst⟩ = iDst := ord.equiv.symm_apply_eq.mpr hdst.symm
  have hiS : ord.equiv.symm ⟨0 + 1, .cone vSrc⟩ = iSrc := ord.equiv.symm_apply_eq.mpr hsrc.symm
  rw [coneBoundaryMatrix_apply_succ_vec ord hj, coneBoundary_single_one,
    coneBoundaryCell_cone_succ]
  change coneChainToVec ord (Finsupp.single (.base e) 1 -
    coneApexIn K F 0 (SemiSimplicialSet.boundary K.complex F 0 (Finsupp.single e 1))) i = _
  rw [hbd, map_sub, coneApexIn_single, coneApexIn_single, coneChainToVec_sub,
    coneChainToVec_sub, coneChainToVec_single, coneChainToVec_single, coneChainToVec_single,
    hiB, hiD, hiS]
  rw [← qToField_eq_of_int (h i)]
  split_ifs <;> norm_num

/-- Column check for a `3`-cone cell `t̂` in `coneBoundaryMatrix` against `D_q`. -/
theorem coneBoundaryMatrix_twoDim_cone_tri_q {K : ZigzagDeltaComplex.{u}} {F : Type v} [Field F]
    [CharZero F] {N : ℕ} (ord : ConeFiltrationOrder K N) (D_q : Fin N → Fin N → ℤ × ℕ)
    {j iBase i0 i1 i2 : Fin N} {t : K.Simplex 2} {e0 e1 e2 : K.Simplex 1}
    (hj : ord.equiv j = ⟨3, .cone t⟩)
    (hBase : ord.equiv iBase = ⟨2, .base t⟩)
    (hf0 : ord.equiv i0 = ⟨2, .cone e0⟩)
    (hf1 : ord.equiv i1 = ⟨2, .cone e1⟩)
    (hf2 : ord.equiv i2 = ⟨2, .cone e2⟩)
    (hbd : SemiSimplicialSet.boundary K.complex F 1 (Finsupp.single t 1) =
      Finsupp.single e0 1 - Finsupp.single e1 1 + Finsupp.single e2 1)
    (h : ∀ i : Fin N, qEq (D_q i j)
      ((if i = iBase then 1 else 0) - ((if i = i0 then 1 else 0) -
        (if i = i1 then 1 else 0) + (if i = i2 then 1 else 0)), 0) = true) :
    ∀ i : Fin N, coneBoundaryMatrix K F ord i j = qToField (D_q i j) := fun i ↦ by
  have hiB : ord.equiv.symm ⟨1 + 1, .base t⟩ = iBase := ord.equiv.symm_apply_eq.mpr hBase.symm
  have hi0 : ord.equiv.symm ⟨1 + 1, .cone e0⟩ = i0 := ord.equiv.symm_apply_eq.mpr hf0.symm
  have hi1 : ord.equiv.symm ⟨1 + 1, .cone e1⟩ = i1 := ord.equiv.symm_apply_eq.mpr hf1.symm
  have hi2 : ord.equiv.symm ⟨1 + 1, .cone e2⟩ = i2 := ord.equiv.symm_apply_eq.mpr hf2.symm
  rw [coneBoundaryMatrix_apply_succ_vec ord hj, coneBoundary_single_one,
    coneBoundaryCell_cone_succ]
  change coneChainToVec ord (Finsupp.single (.base t) 1 -
    coneApexIn K F 1 (SemiSimplicialSet.boundary K.complex F 1 (Finsupp.single t 1))) i = _
  rw [hbd, map_add, map_sub, coneApexIn_single, coneApexIn_single, coneApexIn_single,
    coneChainToVec_sub, coneChainToVec_add, coneChainToVec_sub, coneChainToVec_single,
    coneChainToVec_single, coneChainToVec_single, coneChainToVec_single, hiB, hi0, hi1, hi2]
  rw [← qToField_eq_of_int (h i)]
  split_ifs <;> norm_num

end FiniteBuilders

end Papers.arxiv_2502_17704
