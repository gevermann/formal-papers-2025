module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Ramón Pareja Monturiol, Alejandro Pozas-Kerstjens, and David Pérez-García,
"Tensorization of neural networks for improved privacy and interpretability",
arXiv:2501.06300 (v3; SciPost Phys. Core 8, 095 (2025), DOI: 10.21468/SciPostPhysCore.8.4.095),
https://arxiv.org/abs/2501.06300. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2501_06300.TTRSSAlgorithm

/-!
# Relation with TT-CI: Oseledets–Tyrtyshnikov Nested Cross-Interpolation

Formalization of the relation between TT-RSS and Tensor Train Cross Interpolation (TT-CI) in
`arXiv:2501.06300v3` via Oseledets–Tyrtyshnikov nested cross-interpolation, proved under standard
Lean axioms: nested prefix and suffix interpolation sets, explicit TT-CI cores from skeleton
intersection inverses, prefix and suffix unfolding-factor theorems for arbitrary tensors,
cross-fiber interpolation, exact global reconstruction under bounded TT rank, the joint
intended-domain non-vacuity witness for TT-RSS and TT-CI, and a sharp non-low-rank
cross-interpolation witness.

## Main declarations

* `Papers.«arxiv-2501.06300».IsNestedPrefix`, `Papers.«arxiv-2501.06300».isNestedPrefix_def`,
  `Papers.«arxiv-2501.06300».isNestedPrefix_iff`, `Papers.«arxiv-2501.06300».IsNestedSuffix`,
  `Papers.«arxiv-2501.06300».isNestedSuffix_def`,
  `Papers.«arxiv-2501.06300».isNestedSuffix_iff`.
* `Papers.«arxiv-2501.06300».ttciCores`, `Papers.«arxiv-2501.06300».ttciCores_def`,
  `Papers.«arxiv-2501.06300».ttciCores_cores_zero`,
  `Papers.«arxiv-2501.06300».ttciCores_cores_mid`,
  `Papers.«arxiv-2501.06300».ttciCores_cores_last`.
* `Papers.«arxiv-2501.06300».ttciCores_prefixUnfoldingFactor_eq_of_isNestedPrefix`,
  `Papers.«arxiv-2501.06300».ttciCores_suffixUnfoldingFactor_eq_of_isNestedSuffix`,
  `Papers.«arxiv-2501.06300».ttciCores_interpolates_of_nested`,
  `Papers.«arxiv-2501.06300».eval_ttciCores_eq`.
* `Papers.«arxiv-2501.06300».exists_ttrss_and_ttci_witness_fin_three`,
  `Papers.«arxiv-2501.06300».exists_non_lowRank_ttci_interpolation_witness`.

## Source correspondence

Corresponds to `tensorization.tex` (`arXiv:2501.06300v3`, SciPost
Phys. Core 8, 095 (2025)), Section 2.5:
* Nested interpolation sets: `IsNestedPrefix`, `isNestedPrefix_def`,
  `isNestedPrefix_iff`, `IsNestedSuffix`, `isNestedSuffix_def`, `isNestedSuffix_iff`.
* Explicit TT-CI cores (eqs. (2.28)–(2.29)):
  `ttciCores`, `ttciCores_def`, `ttciCores_cores_zero`, `ttciCores_cores_mid`,
  `ttciCores_cores_last`.
* Oseledets–Tyrtyshnikov nested cross-interpolation and exact TT-CI reconstruction:
  `ttciCores_prefixUnfoldingFactor_eq_of_isNestedPrefix`,
  `ttciCores_suffixUnfoldingFactor_eq_of_isNestedSuffix`,
  `ttciCores_interpolates_of_nested`, `eval_ttciCores_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2501_06300

open TensorTrain
open scoped Matrix

/-! ### 1. Nested prefix and suffix interpolation sets -/

section Nesting

variable {d : ℕ} {n : Fin d → ℕ}

/-- Prefix-index nesting predicate: `Icurr` is nested in `Iprev` via `nestI` if every
`(k + 1)`-prefix pivot `Icurr γ` splits as `(Iprev (nestI γ).1, (nestI γ).2)`. -/
def IsNestedPrefix {k mL mR : ℕ} (hk : k < d)
    (Iprev : Fin mL → PrefixIdx d n k) (Icurr : Fin mR → PrefixIdx d n (k + 1))
    (nestI : Fin mR → Fin mL × Fin (n ⟨k, hk⟩)) : Prop :=
  ∀ γ : Fin mR,
    Icurr γ = (prefixStepEquiv (n := n) k hk).symm (Iprev (nestI γ).1, (nestI γ).2)

/-- Definitional expansion of `IsNestedPrefix`. -/
theorem isNestedPrefix_def {k mL mR : ℕ} (hk : k < d)
    (Iprev : Fin mL → PrefixIdx d n k) (Icurr : Fin mR → PrefixIdx d n (k + 1))
    (nestI : Fin mR → Fin mL × Fin (n ⟨k, hk⟩)) :
    IsNestedPrefix hk Iprev Icurr nestI ↔
      ∀ γ : Fin mR,
        Icurr γ = (prefixStepEquiv (n := n) k hk).symm (Iprev (nestI γ).1, (nestI γ).2) :=
  Iff.rfl

/-- Characterization of `IsNestedPrefix`. -/
@[simp, grind =] theorem isNestedPrefix_iff {k mL mR : ℕ} (hk : k < d)
    (Iprev : Fin mL → PrefixIdx d n k) (Icurr : Fin mR → PrefixIdx d n (k + 1))
    (nestI : Fin mR → Fin mL × Fin (n ⟨k, hk⟩)) :
    IsNestedPrefix hk Iprev Icurr nestI ↔
      ∀ γ : Fin mR,
        Icurr γ = (prefixStepEquiv (n := n) k hk).symm (Iprev (nestI γ).1, (nestI γ).2) :=
  Iff.rfl

/-- Suffix-index nesting predicate: `Jprev` is nested in `Jcurr` via `nestJ` if every
`k`-suffix pivot `Jprev α` splits as `((nestJ α).1, Jcurr (nestJ α).2)`. -/
def IsNestedSuffix {k mL mR : ℕ} (hk : k < d)
    (Jprev : Fin mL → SuffixIdx d n k) (Jcurr : Fin mR → SuffixIdx d n (k + 1))
    (nestJ : Fin mL → Fin (n ⟨k, hk⟩) × Fin mR) : Prop :=
  ∀ α : Fin mL,
    Jprev α = (suffixStepEquiv (n := n) k hk).symm ((nestJ α).1, Jcurr (nestJ α).2)

/-- Definitional expansion of `IsNestedSuffix`. -/
theorem isNestedSuffix_def {k mL mR : ℕ} (hk : k < d)
    (Jprev : Fin mL → SuffixIdx d n k) (Jcurr : Fin mR → SuffixIdx d n (k + 1))
    (nestJ : Fin mL → Fin (n ⟨k, hk⟩) × Fin mR) :
    IsNestedSuffix hk Jprev Jcurr nestJ ↔
      ∀ α : Fin mL,
        Jprev α = (suffixStepEquiv (n := n) k hk).symm ((nestJ α).1, Jcurr (nestJ α).2) :=
  Iff.rfl

/-- Characterization of `IsNestedSuffix`. -/
@[simp, grind =] theorem isNestedSuffix_iff {k mL mR : ℕ} (hk : k < d)
    (Jprev : Fin mL → SuffixIdx d n k) (Jcurr : Fin mR → SuffixIdx d n (k + 1))
    (nestJ : Fin mL → Fin (n ⟨k, hk⟩) × Fin mR) :
    IsNestedSuffix hk Jprev Jcurr nestJ ↔
      ∀ α : Fin mL,
        Jprev α = (suffixStepEquiv (n := n) k hk).symm ((nestJ α).1, Jcurr (nestJ α).2) :=
  Iff.rfl

end Nesting

/-! ### 2. Explicit TT-CI cores and nested cross-interpolation theorems -/

section TTCICores

variable {d : ℕ} {n : Fin d → ℕ} {K : Type*} [CommRing K]

/-- Explicit TT-CI cores constructed from skeleton intersection matrices `M_k = f(I_k, J_k)` over
any commutative ring `K`. -/
noncomputable def ttciCores (hd : 2 ≤ d) (f : ((q : Fin d) → Fin (n q)) → K)
    (r : Fin (d + 1) → ℕ)
    (I : (k : ℕ) → 0 < k → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → PrefixIdx d n k)
    (J : (k : ℕ) → 0 < k → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → SuffixIdx d n k) :
    TTDecomposition d n r K where
  cores p γ x α :=
    if hp0 : p.1 = 0 then
      f (spliceIdx 1 ((prefixIdxOneEquiv (n := n) (by omega)).symm
          (Fin.cast (congr_arg n (Fin.ext hp0)) x))
        (J 1 Nat.zero_lt_one (by omega)
          (Fin.cast (congr_arg r (Fin.ext (show p.1 + 1 = 1 by omega))) α)))
    else if hpl : p.1 + 1 < d then
      let hk0 : 0 < p.1 := Nat.pos_of_ne_zero hp0
      let Mprev := (prefixUnfolding f p.1).submatrix (I p.1 hk0 p.2) (J p.1 hk0 p.2)
      let Bmid : Matrix (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
          (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) K :=
        Matrix.of fun β α' ↦ f (spliceIdx (p.1 + 1)
          ((prefixStepEquiv (n := n) p.1 p.2).symm (I p.1 hk0 p.2 β, x))
          (J (p.1 + 1) (Nat.succ_pos p.1) hpl α'))
      (Mprev⁻¹ * Bmid) (Fin.cast rfl γ) (Fin.cast rfl α)
    else
      let Mlast := (prefixUnfolding f (d - 1)).submatrix
        (I (d - 1) (by omega) (by omega)) (J (d - 1) (by omega) (by omega))
      let Blast : Fin (r ⟨d - 1, by omega⟩) → K := fun β ↦
        f (spliceIdx (d - 1) (I (d - 1) (by omega) (by omega) β)
          ((suffixIdxLastEquiv (n := n) (by omega)).symm
            (Fin.cast (congr_arg n (Fin.ext (show p.1 = d - 1 by omega))) x)))
      (Mlast⁻¹ *ᵥ Blast) (Fin.cast (congr_arg r (Fin.ext (show p.1 = d - 1 by omega))) γ)

/-- Definitional expansion of `ttciCores` entrywise. -/
theorem ttciCores_def (hd : 2 ≤ d) (f : ((q : Fin d) → Fin (n q)) → K)
    (r : Fin (d + 1) → ℕ)
    (I : (k : ℕ) → 0 < k → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → PrefixIdx d n k)
    (J : (k : ℕ) → 0 < k → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → SuffixIdx d n k)
    (p : Fin d) (γ : Fin (r p.castSucc)) (x : Fin (n p)) (α : Fin (r p.succ)) :
    (ttciCores hd f r I J).cores p γ x α =
      if hp0 : p.1 = 0 then
        f (spliceIdx 1 ((prefixIdxOneEquiv (n := n) (by omega)).symm
            (Fin.cast (congr_arg n (Fin.ext hp0)) x))
          (J 1 Nat.zero_lt_one (by omega)
            (Fin.cast (congr_arg r (Fin.ext (show p.1 + 1 = 1 by omega))) α)))
      else if hpl : p.1 + 1 < d then
        let hk0 : 0 < p.1 := Nat.pos_of_ne_zero hp0
        let Mprev := (prefixUnfolding f p.1).submatrix (I p.1 hk0 p.2) (J p.1 hk0 p.2)
        let Bmid : Matrix (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
            (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) K :=
          Matrix.of fun β α' ↦ f (spliceIdx (p.1 + 1)
            ((prefixStepEquiv (n := n) p.1 p.2).symm (I p.1 hk0 p.2 β, x))
            (J (p.1 + 1) (Nat.succ_pos p.1) hpl α'))
        (Mprev⁻¹ * Bmid) (Fin.cast rfl γ) (Fin.cast rfl α)
      else
        let Mlast := (prefixUnfolding f (d - 1)).submatrix
          (I (d - 1) (by omega) (by omega)) (J (d - 1) (by omega) (by omega))
        let Blast : Fin (r ⟨d - 1, by omega⟩) → K := fun β ↦
          f (spliceIdx (d - 1) (I (d - 1) (by omega) (by omega) β)
            ((suffixIdxLastEquiv (n := n) (by omega)).symm
              (Fin.cast (congr_arg n (Fin.ext (show p.1 = d - 1 by omega))) x)))
        (Mlast⁻¹ *ᵥ Blast)
          (Fin.cast (congr_arg r (Fin.ext (show p.1 = d - 1 by omega))) γ) := rfl

/-- Evaluation of core `0` of `ttciCores`. -/
theorem ttciCores_cores_zero (hd : 2 ≤ d) (f : ((q : Fin d) → Fin (n q)) → K)
    (r : Fin (d + 1) → ℕ)
    (I : (k : ℕ) → 0 < k → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → PrefixIdx d n k)
    (J : (k : ℕ) → 0 < k → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → SuffixIdx d n k)
    (γ : Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (x : Fin (n ⟨0, by omega⟩))
    (α : Fin (r ⟨1, by omega⟩)) :
    (ttciCores hd f r I J).cores ⟨0, by omega⟩ γ x α =
      f (spliceIdx 1 ((prefixIdxOneEquiv (n := n) (by omega)).symm x)
        (J 1 Nat.zero_lt_one (by omega) α)) := by
  simp only [ttciCores_def, ↓reduceDIte, Fin.cast_refl, id_eq]

/-- Evaluation of an interior core `k` (`0 < k`, `k + 1 < d`) of `ttciCores`. -/
theorem ttciCores_cores_mid (hd : 2 ≤ d) (f : ((q : Fin d) → Fin (n q)) → K)
    (r : Fin (d + 1) → ℕ)
    (I : (k : ℕ) → 0 < k → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → PrefixIdx d n k)
    (J : (k : ℕ) → 0 < k → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → SuffixIdx d n k)
    (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d)
    (γ : Fin (r ⟨k, by omega⟩)) (x : Fin (n ⟨k, by omega⟩))
    (α : Fin (r ⟨k + 1, by omega⟩)) :
    (ttciCores hd f r I J).cores ⟨k, by omega⟩ γ x α =
      (((prefixUnfolding f k).submatrix (I k hk0 (by omega)) (J k hk0 (by omega)))⁻¹ *
        (Matrix.of fun (β : Fin (r ⟨k, by omega⟩)) (α' : Fin (r ⟨k + 1, by omega⟩)) ↦
          f (spliceIdx (k + 1)
            ((prefixStepEquiv (n := n) k (by omega)).symm (I k hk0 (by omega) β, x))
            (J (k + 1) (Nat.succ_pos k) hk1 α')) :
          Matrix (Fin (r ⟨k, by omega⟩)) (Fin (r ⟨k + 1, by omega⟩)) K)) γ α := by
  have hk0' : k ≠ 0 := Nat.ne_of_gt hk0
  simp only [ttciCores_def, hk0', ↓reduceDIte, hk1, Fin.cast_refl, id_eq]

/-- Evaluation of the last core `d - 1` of `ttciCores`. -/
theorem ttciCores_cores_last (hd : 2 ≤ d) (f : ((q : Fin d) → Fin (n q)) → K)
    (r : Fin (d + 1) → ℕ)
    (I : (k : ℕ) → 0 < k → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → PrefixIdx d n k)
    (J : (k : ℕ) → 0 < k → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → SuffixIdx d n k)
    (γ : Fin (r ⟨d - 1, by omega⟩)) (x : Fin (n ⟨d - 1, by omega⟩))
    (α : Fin (r (⟨d - 1, by omega⟩ : Fin d).succ)) :
    (ttciCores hd f r I J).cores ⟨d - 1, by omega⟩ γ x α =
      (((prefixUnfolding f (d - 1)).submatrix
        (I (d - 1) (by omega) (by omega)) (J (d - 1) (by omega) (by omega)))⁻¹ *ᵥ
        fun β ↦ f (spliceIdx (d - 1) (I (d - 1) (by omega) (by omega) β)
          ((suffixIdxLastEquiv (n := n) (by omega)).symm x))) γ := by
  have hne0 : d - 1 ≠ 0 := by omega
  have hnotlt : ¬ (d - 1 + 1 < d) := by omega
  simp only [ttciCores_def, hne0, ↓reduceDIte, hnotlt, Fin.cast_refl, id_eq]

/-- **Oseledets–Tyrtyshnikov Nested Prefix Unfolding-Factor Theorem**: for an arbitrary tensor
`f`, if `r 0 = 1`, the prefix interpolation sets `I_k` are nested (`IsNestedPrefix`), and every
intersection matrix `M_k = (prefixUnfolding f k).submatrix (I k) (J k)` has unit determinant,
then `prefixUnfoldingFactor (ttciCores ...) k` restricted to rows `I k` equals `M_k`. -/
theorem ttciCores_prefixUnfoldingFactor_eq_of_isNestedPrefix {hd : 2 ≤ d}
    (f : ((q : Fin d) → Fin (n q)) → K) (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1)
    (I : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → PrefixIdx d n k)
    (J : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → SuffixIdx d n k)
    (hnestI : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d),
      ∃ nestI : Fin (r ⟨k + 1, by omega⟩) → Fin (r ⟨k, by omega⟩) × Fin (n ⟨k, by omega⟩),
        IsNestedPrefix (n := n) (by omega) (I k hk0 (by omega))
          (I (k + 1) (Nat.succ_pos k) hk1) nestI)
    (hdet : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d),
      IsUnit ((prefixUnfolding f k).submatrix (I k hk0 hkd) (J k hk0 hkd)).det)
    (k : ℕ) (hk0 : 0 < k) (hkd : k < d)
    (γ α : Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) :
    have : NeZero (r 0) := ⟨by rw [hr0]; exact Nat.one_ne_zero⟩
    prefixUnfoldingFactor (ttciCores hd f r I J) k hkd.le (I k hk0 hkd γ) α =
      (prefixUnfolding f k).submatrix (I k hk0 hkd) (J k hk0 hkd) γ α := by
  dsimp only
  have hne0 : NeZero (r 0) := ⟨by rw [hr0]; exact Nat.one_ne_zero⟩
  induction k with
  | zero => exact absurd hk0 (Nat.lt_irrefl 0)
  | succ k ih =>
    by_cases hkzero : k = 0
    · subst hkzero
      let x := prefixIdxOneEquiv (n := n) (by omega) (I 1 Nat.zero_lt_one hkd γ)
      have hx : (prefixIdxOneEquiv (n := n) (by omega)).symm x = I 1 Nat.zero_lt_one hkd γ :=
        (prefixIdxOneEquiv (n := n) (by omega)).symm_apply_apply _
      change prefixUnfoldingFactor (ttciCores hd f r I J) 1 hkd.le (I 1 hk0 hkd γ) α = _
      rw [← hx, prefixUnfoldingFactor_one, ttciCores_cores_zero, hx]; rfl
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hkzero
      obtain ⟨nestI, hnest⟩ := hnestI k hkpos hkd
      have hnestγ := hnest γ
      rw [hnestγ, prefixUnfoldingFactor_succ]
      have hklt : k < d := by omega
      have hih : ∀ (β : Fin (r ⟨k, by omega⟩)),
          prefixUnfoldingFactor (ttciCores hd f r I J) k hklt.le
            (I k hkpos hklt (nestI γ).1) β =
          (prefixUnfolding f k).submatrix (I k hkpos hklt) (J k hkpos hklt)
            (nestI γ).1 β := fun β ↦ ih hkpos hklt (nestI γ).1 β
      simp_rw [hih, ttciCores_cores_mid hd f r I J k hkpos hkd]
      let Mk := (prefixUnfolding f k).submatrix (I k hkpos (by omega)) (J k hkpos (by omega))
      let Bmid : Matrix (Fin (r ⟨k, by omega⟩)) (Fin (r ⟨k + 1, by omega⟩)) K :=
        Matrix.of fun β α' ↦ f (spliceIdx (k + 1)
          ((prefixStepEquiv (n := n) k (by omega)).symm (I k hkpos (by omega) β, (nestI γ).2))
          (J (k + 1) (Nat.succ_pos k) hkd α'))
      have hmul : (∑ β : Fin (r ⟨k, by omega⟩), Mk (nestI γ).1 β * (Mk⁻¹ * Bmid) β α) =
          (Mk * (Mk⁻¹ * Bmid)) (nestI γ).1 α := by rw [Matrix.mul_apply]
      rw [hmul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hdet k hkpos (by omega)),
        Matrix.one_mul]
      simp only [Bmid, Matrix.of_apply, ← hnestγ]; rfl

/-- **Oseledets–Tyrtyshnikov Nested Suffix Unfolding-Factor Theorem**: for an arbitrary tensor
`f`, if `r (Fin.last d) = 1`, the suffix interpolation sets `J_k` are nested (`IsNestedSuffix`),
and every intersection matrix `M_k = (prefixUnfolding f k).submatrix (I k) (J k)` has unit
determinant, then `suffixUnfoldingFactor (ttciCores ...) k` restricted to columns `J k` equals
the Kronecker delta `δ_{α, η}`. -/
theorem ttciCores_suffixUnfoldingFactor_eq_of_isNestedSuffix {hd : 2 ≤ d}
    (f : ((q : Fin d) → Fin (n q)) → K) (r : Fin (d + 1) → ℕ) (hrd : r (Fin.last d) = 1)
    (I : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → PrefixIdx d n k)
    (J : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → SuffixIdx d n k)
    (hnestJ : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d),
      ∃ nestJ : Fin (r ⟨k, by omega⟩) → Fin (n ⟨k, by omega⟩) × Fin (r ⟨k + 1, by omega⟩),
        IsNestedSuffix (n := n) (by omega) (J k hk0 (by omega))
          (J (k + 1) (Nat.succ_pos k) hk1) nestJ)
    (hdet : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d),
      IsUnit ((prefixUnfolding f k).submatrix (I k hk0 hkd) (J k hk0 hkd)).det)
    (k : ℕ) (hk0 : 0 < k) (hkd : k < d)
    (α η : Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) :
    have : NeZero (r (Fin.last d)) := ⟨by rw [hrd]; exact Nat.one_ne_zero⟩
    suffixUnfoldingFactor (ttciCores hd f r I J) k hkd.le α (J k hk0 hkd η) =
      if α = η then 1 else 0 := by
  dsimp only
  have hned : NeZero (r (Fin.last d)) := ⟨by rw [hrd]; exact Nat.one_ne_zero⟩
  generalize hs : d - 1 - k = s
  induction s generalizing k hk0 hkd α η with
  | zero =>
    have hkeq : k = d - 1 := by omega
    subst hkeq
    let x := suffixIdxLastEquiv (n := n) (by omega) (J (d - 1) hk0 hkd η)
    have hx : (suffixIdxLastEquiv (n := n) (by omega)).symm x = J (d - 1) hk0 hkd η :=
      (suffixIdxLastEquiv (n := n) (by omega)).symm_apply_apply _
    have h1 : J (d - 1) hk0 hkd η = (suffixStepEquiv (n := n) (d - 1) hkd).symm
        (x, fun q ↦ absurd q.2 (by have := q.1.2; omega)) := by
      rw [← hx]; funext ⟨q, hq⟩
      have hql : q = ⟨d - 1, hkd⟩ := Fin.ext (show q.1 = d - 1 by have := q.2; omega)
      subst hql; simp
    rw [h1, suffixUnfoldingFactor_of_lt]
    have hcast : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
    have hlast_eq : ∀ (m : ℕ) (hm : m = d) (v : SuffixIdx d n m)
        (β : Fin (r ⟨m, Nat.lt_succ_of_le hm.le⟩)),
        suffixUnfoldingFactor (ttciCores hd f r I J) m hm.le β v =
          if β.1 = 0 then 1 else 0 := by
      rintro _ rfl v β; exact suffixUnfoldingFactor_last _ v β
    have hzero : 0 < r (⟨d - 1, hkd⟩ : Fin d).succ := by
      have hlast : (⟨d - 1, hkd⟩ : Fin d).succ = Fin.last d := Fin.ext hcast
      rw [hlast]; exact NeZero.pos (r (Fin.last d))
    have hsub : ∀ β : Fin (r ⟨d - 1 + 1, Nat.succ_lt_succ hkd⟩),
        (ttciCores hd f r I J).cores ⟨d - 1, hkd⟩ α x β *
          suffixUnfoldingFactor (ttciCores hd f r I J) (d - 1 + 1) hkd β
            (fun q ↦ absurd q.2 (by have := q.1.2; omega)) =
        if β = ⟨0, hzero⟩ then (ttciCores hd f r I J).cores ⟨d - 1, hkd⟩ α x β else 0 := fun β ↦ by
      rw [hlast_eq (d - 1 + 1) hcast]
      by_cases hβ : β = ⟨0, hzero⟩
      · subst hβ; simp
      · have hβ0 : β.1 ≠ 0 := fun h ↦ hβ (Fin.ext h)
        simp [hβ, hβ0]
    simp_rw [hsub]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ttciCores_cores_last]
    let Mlast := (prefixUnfolding f (d - 1)).submatrix
      (I (d - 1) (by omega) (by omega)) (J (d - 1) (by omega) (by omega))
    have hBlast : (fun β ↦ f (spliceIdx (d - 1) (I (d - 1) (by omega) (by omega) β)
        ((suffixIdxLastEquiv (n := n) (by omega)).symm x))) = fun β ↦ Mlast β η :=
      funext fun β ↦ by rw [hx]; rfl
    rw [hBlast, show (Mlast⁻¹ *ᵥ fun β ↦ Mlast β η) α = (Mlast⁻¹ * Mlast) α η by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply],
      Matrix.nonsing_inv_mul _ (hdet (d - 1) (by omega) (by omega)), Matrix.one_apply]
  | succ s ih =>
    have hk1 : k + 1 < d := by omega
    obtain ⟨nestJ, hnest⟩ := hnestJ k hk0 hk1
    have hnestη := hnest η
    rw [hnestη, suffixUnfoldingFactor_of_lt]
    have hih : ∀ γ : Fin (r ⟨k + 1, Nat.succ_lt_succ hkd⟩),
        suffixUnfoldingFactor (ttciCores hd f r I J) (k + 1) hkd γ
            (J (k + 1) (Nat.succ_pos k) hk1 (nestJ η).2) =
          if γ = (nestJ η).2 then 1 else 0 :=
      fun γ ↦ ih (k + 1) (Nat.succ_pos k) hk1 γ (nestJ η).2 (by omega)
    simp_rw [hih]; simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [ttciCores_cores_mid hd f r I J k hk0 hk1]
    let Mk := (prefixUnfolding f k).submatrix (I k hk0 hkd) (J k hk0 hkd)
    let Bmid : Matrix (Fin (r ⟨k, by omega⟩)) (Fin (r ⟨k + 1, by omega⟩)) K :=
      Matrix.of fun β α' ↦ f (spliceIdx (k + 1)
        ((prefixStepEquiv (n := n) k (by omega)).symm (I k hk0 (by omega) β, (nestJ η).1))
        (J (k + 1) (Nat.succ_pos k) hk1 α'))
    have hBcol : ∀ β, Bmid β (nestJ η).2 = Mk β η := fun β ↦ by
      simp only [Bmid, Matrix.of_apply, spliceIdx_prefixStepEquiv_symm, ← hnestη]; rfl
    have hsum : (Mk⁻¹ * Bmid) α (nestJ η).2 = (Mk⁻¹ * Mk) α η := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun β _ ↦ congrArg (Mk⁻¹ α β * ·) (hBcol β)
    rw [hsum, Matrix.nonsing_inv_mul _ (hdet k hk0 hkd), Matrix.one_apply]

/-- **Oseledets–Tyrtyshnikov Nested TT-CI Interpolation Theorem**: for an arbitrary tensor `f`
(with no low-rank assumption on `f`), if `r 0 = 1`, `r (Fin.last d) = 1`, both `I` and `J` are
nested (`IsNestedPrefix` and `IsNestedSuffix`), and every intersection matrix `M_k` has unit
determinant, then `(ttciCores hd f r I J).eval` interpolates `f` on every skeleton entry,
first-mode fiber, interior cross fiber, and last-mode fiber. -/
theorem ttciCores_interpolates_of_nested {hd : 2 ≤ d}
    (f : ((q : Fin d) → Fin (n q)) → K) (r : Fin (d + 1) → ℕ)
    (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (I : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → PrefixIdx d n k)
    (J : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → SuffixIdx d n k)
    (hnestI : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d),
      ∃ nestI : Fin (r ⟨k + 1, by omega⟩) → Fin (r ⟨k, by omega⟩) × Fin (n ⟨k, by omega⟩),
        IsNestedPrefix (n := n) (by omega) (I k hk0 (by omega))
          (I (k + 1) (Nat.succ_pos k) hk1) nestI)
    (hnestJ : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d),
      ∃ nestJ : Fin (r ⟨k, by omega⟩) → Fin (n ⟨k, by omega⟩) × Fin (r ⟨k + 1, by omega⟩),
        IsNestedSuffix (n := n) (by omega) (J k hk0 (by omega))
          (J (k + 1) (Nat.succ_pos k) hk1) nestJ)
    (hdet : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d),
      IsUnit ((prefixUnfolding f k).submatrix (I k hk0 hkd) (J k hk0 hkd)).det) :
    have : NeZero (r 0) := ⟨by rw [hr0]; exact Nat.one_ne_zero⟩
    have : NeZero (r (Fin.last d)) := ⟨by rw [hrd]; exact Nat.one_ne_zero⟩
    (∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d) (γ η : Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)),
      (ttciCores hd f r I J).eval (spliceIdx k (I k hk0 hkd γ) (J k hk0 hkd η)) =
        f (spliceIdx k (I k hk0 hkd γ) (J k hk0 hkd η))) ∧
    (∀ (x : Fin (n ⟨0, by omega⟩)) (η : Fin (r ⟨1, by omega⟩)),
      (ttciCores hd f r I J).eval (spliceIdx 1 ((prefixIdxOneEquiv (n := n) (by omega)).symm x)
        (J 1 Nat.zero_lt_one (by omega) η)) =
        f (spliceIdx 1 ((prefixIdxOneEquiv (n := n) (by omega)).symm x)
          (J 1 Nat.zero_lt_one (by omega) η))) ∧
    (∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < d) (γ : Fin (r ⟨k, by omega⟩))
      (x : Fin (n ⟨k, by omega⟩)) (η : Fin (r ⟨k + 1, by omega⟩)),
      (ttciCores hd f r I J).eval (spliceIdx (k + 1)
        ((prefixStepEquiv (n := n) k (by omega)).symm (I k hk0 (by omega) γ, x))
        (J (k + 1) (Nat.succ_pos k) hk1 η)) =
        f (spliceIdx (k + 1) ((prefixStepEquiv (n := n) k (by omega)).symm
          (I k hk0 (by omega) γ, x)) (J (k + 1) (Nat.succ_pos k) hk1 η))) ∧
    (∀ (γ : Fin (r ⟨d - 1, by omega⟩)) (x : Fin (n ⟨d - 1, by omega⟩)),
      (ttciCores hd f r I J).eval (spliceIdx (d - 1) (I (d - 1) (by omega) (by omega) γ)
        ((suffixIdxLastEquiv (n := n) (by omega)).symm x)) =
        f (spliceIdx (d - 1) (I (d - 1) (by omega) (by omega) γ)
          ((suffixIdxLastEquiv (n := n) (by omega)).symm x))) := by
  dsimp only
  have hne0 : NeZero (r 0) := ⟨by rw [hr0]; exact Nat.one_ne_zero⟩
  have hned : NeZero (r (Fin.last d)) := ⟨by rw [hrd]; exact Nat.one_ne_zero⟩
  let T := ttciCores hd f r I J
  have hpref :=
    ttciCores_prefixUnfoldingFactor_eq_of_isNestedPrefix (hd := hd) f r hr0 I J hnestI hdet
  have hsuf :=
    ttciCores_suffixUnfoldingFactor_eq_of_isNestedSuffix (hd := hd) f r hrd I J hnestJ hdet
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk0 hkd γ η
    rw [← prefixUnfolding_apply T.eval k, prefixUnfolding_eval_eq_mul T k hkd.le,
      Matrix.mul_apply]
    have hterm : ∀ α, prefixUnfoldingFactor T k hkd.le (I k hk0 hkd γ) α *
          suffixUnfoldingFactor T k hkd.le α (J k hk0 hkd η) =
        if α = η then (prefixUnfolding f k).submatrix (I k hk0 hkd) (J k hk0 hkd) γ α else 0 :=
      fun α ↦ by rw [hpref k hk0 hkd γ α, hsuf k hk0 hkd α η]; split_ifs <;> simp
    simp_rw [hterm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
  · intro x η
    rw [← prefixUnfolding_apply T.eval 1, prefixUnfolding_eval_eq_mul T 1 (by omega),
      Matrix.mul_apply]
    have hterm : ∀ α, prefixUnfoldingFactor T 1 (by omega)
          ((prefixIdxOneEquiv (n := n) (by omega)).symm x) α *
          suffixUnfoldingFactor T 1 (by omega) α (J 1 Nat.zero_lt_one (by omega) η) =
        if α = η then T.cores ⟨0, by omega⟩ ⟨0, NeZero.pos (r 0)⟩ x α else 0 := fun α ↦ by
      rw [prefixUnfoldingFactor_one T (by omega) x α, hsuf 1 Nat.zero_lt_one (by omega) α η]
      split_ifs <;> simp
    simp_rw [hterm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact ttciCores_cores_zero hd f r I J ⟨0, NeZero.pos (r 0)⟩ x η
  · intro k hk0 hk1 γ x η
    rw [← prefixUnfolding_apply T.eval (k + 1), prefixUnfolding_eval_eq_mul T (k + 1) hk1.le,
      Matrix.mul_apply]
    have hterm : ∀ α', prefixUnfoldingFactor T (k + 1) hk1.le
          ((prefixStepEquiv (n := n) k (by omega)).symm (I k hk0 (by omega) γ, x)) α' *
          suffixUnfoldingFactor T (k + 1) hk1.le α' (J (k + 1) (Nat.succ_pos k) hk1 η) =
        if α' = η then prefixUnfoldingFactor T (k + 1) hk1.le
          ((prefixStepEquiv (n := n) k (by omega)).symm (I k hk0 (by omega) γ, x)) α' else 0 :=
      fun α' ↦ by rw [hsuf (k + 1) (Nat.succ_pos k) hk1 α' η]; split_ifs <;> simp
    simp_rw [hterm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      prefixUnfoldingFactor_succ T k (by omega)]
    let Mk := (prefixUnfolding f k).submatrix (I k hk0 (by omega)) (J k hk0 (by omega))
    let Bmid : Matrix (Fin (r ⟨k, by omega⟩)) (Fin (r ⟨k + 1, by omega⟩)) K :=
      Matrix.of fun β α' ↦ f (spliceIdx (k + 1)
        ((prefixStepEquiv (n := n) k (by omega)).symm (I k hk0 (by omega) β, x))
        (J (k + 1) (Nat.succ_pos k) hk1 α'))
    have hsum : (∑ β : Fin (r ⟨k, by omega⟩),
        prefixUnfoldingFactor T k (by omega) (I k hk0 (by omega) γ) β *
          T.cores ⟨k, by omega⟩ β x η) = (Mk * (Mk⁻¹ * Bmid)) γ η := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [hpref k hk0 (by omega) γ β]
      exact congrArg (Mk γ β * ·) (ttciCores_cores_mid hd f r I J k hk0 hk1 β x η)
    rw [hsum, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hdet k hk0 (by omega)),
      Matrix.one_mul]; rfl
  · intro γ x
    rw [← prefixUnfolding_apply T.eval (d - 1),
      prefixUnfolding_eval_last T (by omega) (I (d - 1) (by omega) (by omega) γ) x]
    let Mlast := (prefixUnfolding f (d - 1)).submatrix
      (I (d - 1) (by omega) (by omega)) (J (d - 1) (by omega) (by omega))
    let Blast : Fin (r ⟨d - 1, by omega⟩) → K := fun β ↦
      f (spliceIdx (d - 1) (I (d - 1) (by omega) (by omega) β)
        ((suffixIdxLastEquiv (n := n) (by omega)).symm x))
    have hsum : (∑ β : Fin (r ⟨d - 1, by omega⟩),
        prefixUnfoldingFactor T (d - 1) (Nat.sub_le d 1) (I (d - 1) (by omega) (by omega) γ) β *
          T.cores ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ β x
            ⟨0, by
              have hlast : (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ =
                  Fin.last d := Fin.ext (show d - 1 + 1 = d by omega)
              rw [hlast]; exact NeZero.pos (r (Fin.last d))⟩) =
        (Mlast *ᵥ (Mlast⁻¹ *ᵥ Blast)) γ := by
      simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [hpref (d - 1) (by omega) (by omega) γ β]
      exact congrArg (Mlast γ β * ·) (ttciCores_cores_last hd f r I J β x _)
    rw [hsum, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hdet (d - 1) (by omega) (by omega)),
      Matrix.one_mulVec]

end TTCICores

section TTCIGlobal

variable {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]

private lemma prefixUnfolding_eq_curApprox_of_admitsTT
    {f : ((q : Fin d) → Fin (n q)) → K} {r : Fin (d + 1) → ℕ}
    (hadm : AdmitsTTWithRanks r f) (k : ℕ) (hkd : k < d)
    (I_k : Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → PrefixIdx d n k)
    (J_k : Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → SuffixIdx d n k)
    (hdet : IsUnit ((prefixUnfolding f k).submatrix I_k J_k).det) :
    Matrix.curApprox (prefixUnfolding f k) I_k J_k = prefixUnfolding f k := by
  obtain ⟨hr0, hrd, T, hT⟩ := (admitsTTWithRanks_def r f).mp hadm
  have hne0 : NeZero (r 0) := ⟨by rw [hr0]; exact Nat.one_ne_zero⟩
  have hned : NeZero (r (Fin.last d)) := ⟨by rw [hrd]; exact Nat.one_ne_zero⟩
  have hTe : T.eval = f := funext fun i ↦ by rw [TTDecomposition.eval_def]; exact hT i
  rw [← hTe] at hdet ⊢
  exact Matrix.curApprox_eq_of_factor (prefixUnfolding_eval_eq_mul T k hkd.le) I_k J_k hdet

/-- **Exact Global TT-CI Reconstruction Theorem**: if `f` admits a TT representation with bond
ranks `r` (`AdmitsTTWithRanks r f`) and every skeleton intersection matrix
`M_k = (prefixUnfolding f k).submatrix (I k) (J k)` has unit determinant, then the explicit TT-CI
cores `ttciCores` satisfy `(ttciCores ...).eval = f` identically. -/
theorem eval_ttciCores_eq {hd : 2 ≤ d}
    (f : ((q : Fin d) → Fin (n q)) → K) (r : Fin (d + 1) → ℕ)
    (hadm : AdmitsTTWithRanks r f)
    (I : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → PrefixIdx d n k)
    (J : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → SuffixIdx d n k)
    (hdet : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < d),
      IsUnit ((prefixUnfolding f k).submatrix (I k hk0 hkd) (J k hk0 hkd)).det) :
    have : NeZero (r 0) := ⟨by
      obtain ⟨hr0, _⟩ := (admitsTTWithRanks_def r f).mp hadm; rw [hr0]; exact Nat.one_ne_zero⟩
    have : NeZero (r (Fin.last d)) := ⟨by
      obtain ⟨_, hrd, _⟩ := (admitsTTWithRanks_def r f).mp hadm; rw [hrd]; exact Nat.one_ne_zero⟩
    (ttciCores hd f r I J).eval = f := by
  obtain ⟨hr0, hrd, _⟩ := (admitsTTWithRanks_def r f).mp hadm
  have hne0 : NeZero (r 0) := ⟨by rw [hr0]; exact Nat.one_ne_zero⟩
  have hned : NeZero (r (Fin.last d)) := ⟨by rw [hrd]; exact Nat.one_ne_zero⟩
  let Φ : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (PrefixIdx d n k) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) K :=
    fun k hk0 hkd ↦ (prefixUnfolding f k).submatrix id (J k hk0 hkd)
  have hCDE : SatisfiesCDE hd f r hr0 hrd Φ (ttciCores hd f r I J) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x α; rw [ttciCores_cores_zero]; rfl
    · intro k hk0 hk1 x α
      let Mk := (prefixUnfolding f k).submatrix (I k hk0 (by omega)) (J k hk0 (by omega))
      let Bmid : Matrix (Fin (r ⟨k, by omega⟩)) (Fin (r ⟨k + 1, by omega⟩)) K :=
        Matrix.of fun β α' ↦ f (spliceIdx (k + 1)
          ((prefixStepEquiv (n := n) k (by omega)).symm (I k hk0 (by omega) β, x))
          (J (k + 1) (Nat.succ_pos k) hk1 α'))
      have hGcol : (fun γ ↦ (ttciCores hd f r I J).cores ⟨k, by omega⟩ γ x α) =
          fun γ ↦ (Mk⁻¹ * Bmid) γ α :=
        funext fun γ ↦ ttciCores_cores_mid hd f r I J k hk0 hk1 γ x α
      rw [hGcol]
      have hcur := prefixUnfolding_eq_curApprox_of_admitsTT hadm k (by omega)
        (I k hk0 (by omega)) (J k hk0 (by omega)) (hdet k hk0 (by omega))
      funext u
      have hLHS : (Φ k hk0 (by omega)).mulVec (fun γ ↦ (Mk⁻¹ * Bmid) γ α) u =
          ((Φ k hk0 (by omega) * Mk⁻¹) * Bmid) u α := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
        calc ∑ i, Φ k hk0 (by omega) u i * ∑ j, Mk⁻¹ i j * Bmid j α
            = ∑ i, ∑ j, Φ k hk0 (by omega) u i * Mk⁻¹ i j * Bmid j α :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
          _ = ∑ j, (∑ i, Φ k hk0 (by omega) u i * Mk⁻¹ i j) * Bmid j α := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hLHS]
      have hcalc : (Φ k hk0 (by omega) * Mk⁻¹ * Bmid) u α =
          (Matrix.curApprox (prefixUnfolding f k) (I k hk0 (by omega)) (J k hk0 (by omega)))
            u ((suffixStepEquiv (n := n) k (by omega)).symm
              (x, J (k + 1) (Nat.succ_pos k) hk1 α)) := by
        rw [Matrix.curApprox_def, Matrix.curCore_def, Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun β _ ↦ congrArg _ ?_
        simp only [Bmid, Matrix.of_apply, Matrix.submatrix_apply, prefixUnfolding_apply,
          spliceIdx_prefixStepEquiv_symm, id_eq]
      rw [hcalc, hcur]
      simp only [Φ, Matrix.submatrix_apply, id_eq, prefixUnfolding_prefixStepEquiv_symm]
    · intro x
      let Mlast := (prefixUnfolding f (d - 1)).submatrix
        (I (d - 1) (by omega) (by omega)) (J (d - 1) (by omega) (by omega))
      let Blast : Fin (r ⟨d - 1, by omega⟩) → K := fun β ↦
        f (spliceIdx (d - 1) (I (d - 1) (by omega) (by omega) β)
          ((suffixIdxLastEquiv (n := n) (by omega)).symm x))
      have hGcol : (fun γ : Fin (r ⟨d - 1, by omega⟩) ↦ (ttciCores hd f r I J).cores
          ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ γ x
          ⟨0, by
            have hlast : (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ =
                Fin.last d := Fin.ext (show d - 1 + 1 = d by omega)
            rw [hlast, hrd]; exact Nat.zero_lt_one⟩) = Mlast⁻¹ *ᵥ Blast :=
        funext fun γ ↦ ttciCores_cores_last hd f r I J γ x _
      rw [hGcol]
      have hcur := prefixUnfolding_eq_curApprox_of_admitsTT hadm (d - 1) (by omega)
        (I (d - 1) (by omega) (by omega)) (J (d - 1) (by omega) (by omega))
        (hdet (d - 1) (by omega) (by omega))
      funext u; rw [Matrix.mulVec_mulVec]
      have hcur_apply : ((Φ (d - 1) (by omega) (by omega) * Mlast⁻¹) *ᵥ Blast) u =
          (Matrix.curApprox (prefixUnfolding f (d - 1))
            (I (d - 1) (by omega) (by omega)) (J (d - 1) (by omega) (by omega)))
            u ((suffixIdxLastEquiv (n := n) (by omega)).symm x) := by
        simp only [Matrix.curApprox_def, Matrix.curCore_def, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, Matrix.submatrix_apply, prefixUnfolding_apply, Blast, Φ, Mlast, id_eq]
      rw [hcur_apply, hcur]
  exact eval_eq_of_satisfiesCDE hCDE

end TTCIGlobal

/-! ### 3. Joint intended-domain non-vacuity and non-low-rank interpolation witnesses -/

section Witnesses

private noncomputable def ghzTensor : ((q : Fin 3) → Fin ((![2, 2, 2] : Fin 3 → ℕ) q)) → ℝ :=
  fun i ↦ if (i 0).1 = (i 1).1 ∧ (i 1).1 = (i 2).1 then 1 else 0

private lemma ghzTensor_admitsTT :
    AdmitsTTWithRanks (![1, 2, 2, 1] : Fin 4 → ℕ) ghzTensor := by
  let n : Fin 3 → ℕ := ![2, 2, 2]; let r : Fin 4 → ℕ := ![1, 2, 2, 1]
  have hne0 : NeZero (r 0) := ⟨by decide⟩; have hned : NeZero (r (Fin.last 3)) := ⟨by decide⟩
  let T : TTDecomposition 3 n r ℝ :=
    { cores := fun p γ x α ↦
        if p.1 = 0 then (if x.1 = α.1 then 1 else 0)
        else if p.1 = 1 then (if γ.1 = x.1 ∧ x.1 = α.1 then 1 else 0)
        else (if γ.1 = x.1 then 1 else 0) }
  have hTeval : T.eval = ghzTensor := by
    funext i
    rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
      TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul]
    simp only [Matrix.mul_apply, TTDecomposition.slice_apply]
    have hsum1 : ∀ β : Fin (r ⟨2, by decide⟩),
        (∑ α : Fin (r ⟨1, by decide⟩),
          T.cores ⟨0, by decide⟩ ⟨0, NeZero.pos (r 0)⟩ (i ⟨0, by decide⟩) α *
            T.cores ⟨1, by decide⟩ α (i ⟨1, by decide⟩) β) =
        if (i 0).1 = (i 1).1 ∧ (i 1).1 = β.1 then 1 else 0 := by
      intro β
      have hterm : ∀ α : Fin (r ⟨1, by decide⟩),
          T.cores ⟨0, by decide⟩ ⟨0, NeZero.pos (r 0)⟩ (i ⟨0, by decide⟩) α *
            T.cores ⟨1, by decide⟩ α (i ⟨1, by decide⟩) β =
          if α = ⟨(i 0).1, by have := (i 0).2; exact this⟩ then
            (if (i 0).1 = (i 1).1 ∧ (i 1).1 = β.1 then 1 else 0) else 0 := by
        intro α
        simp only [T, ↓reduceIte, Nat.one_ne_zero]
        by_cases hα : α.1 = (i 0).1
        · have hαeq : α = ⟨(i 0).1, by have := (i 0).2; exact this⟩ := Fin.ext hα
          simp [hαeq]
        · have hαne : α ≠ ⟨(i 0).1, by have := (i 0).2; exact this⟩ :=
            fun h ↦ hα (congr_arg Fin.val h)
          have hne0' : (i 0).1 ≠ α.1 := fun h ↦ hα h.symm
          simp [hαne, hne0']
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hsum1]
    have hterm2 : ∀ β : Fin (r ⟨2, by decide⟩),
        (if (i 0).1 = (i 1).1 ∧ (i 1).1 = β.1 then (1 : ℝ) else 0) *
          T.cores ⟨2, by decide⟩ β (i ⟨2, by decide⟩) ⟨0, NeZero.pos (r (Fin.last 3))⟩ =
        if β = ⟨(i 1).1, by have := (i 1).2; exact this⟩ then
          (if (i 0).1 = (i 1).1 ∧ (i 1).1 = (i 2).1 then 1 else 0) else 0 := by
      intro β
      simp only [T, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      by_cases hβ : β.1 = (i 1).1
      · have hβeq : β = ⟨(i 1).1, by have := (i 1).2; exact this⟩ := Fin.ext hβ
        by_cases h01 : (i 0).1 = (i 1).1 <;> simp [hβeq, h01]
      · have hβne : β ≠ ⟨(i 1).1, by have := (i 1).2; exact this⟩ :=
          fun h ↦ hβ (congr_arg Fin.val h)
        have hne' : (i 1).1 ≠ β.1 := fun h ↦ hβ h.symm
        simp [hβne, hne']
    simp_rw [hterm2]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ghzTensor]
  change AdmitsTTWithRanks r ghzTensor
  exact (admitsTTWithRanks_iff_eval r ghzTensor).mpr ⟨rfl, rfl, T, hTeval⟩

private lemma ghzTensor_submatrix_eq_one
    (pivots : Fin 2 → (q : Fin 3) → Fin ((![2, 2, 2] : Fin 3 → ℕ) q))
    (hpiv : ∀ (i : Fin 2) (q : Fin 3), (pivots i q).1 = i.1)
    (k : ℕ) (hk0 : 0 < k) (hkd : k < 3) :
    ((prefixUnfolding ghzTensor k).submatrix
      (fun β : Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) ⟨k, Nat.lt_succ_of_le hkd.le⟩) ↦
        pivotPrefix pivots k ⟨β.1, by
          have hkeq : k = 1 ∨ k = 2 := by omega
          rcases hkeq with rfl | rfl <;> exact β.2⟩)
      (fun η : Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) ⟨k, Nat.lt_succ_of_le hkd.le⟩) ↦
        pivotSuffix pivots k ⟨η.1, by
          have hkeq : k = 1 ∨ k = 2 := by omega
          rcases hkeq with rfl | rfl <;> exact η.2⟩)) = 1 := by
  have hkeq : k = 1 ∨ k = 2 := by omega
  rcases hkeq with rfl | rfl <;> (ext α β; simp only [Matrix.submatrix_apply,
    prefixUnfolding_apply, Matrix.one_apply, ghzTensor])
  · have h0 : (spliceIdx 1 (pivotPrefix pivots 1 ⟨α.1, α.2⟩)
        (pivotSuffix pivots 1 ⟨β.1, β.2⟩) 0).1 = α.1 := by
      rw [spliceIdx_of_lt _ _ (by decide : (0 : Fin 3).1 < 1)]; exact hpiv _ _
    have h1 : (spliceIdx 1 (pivotPrefix pivots 1 ⟨α.1, α.2⟩)
        (pivotSuffix pivots 1 ⟨β.1, β.2⟩) 1).1 = β.1 := by
      rw [spliceIdx_of_ge _ _ (by decide : 1 ≤ (1 : Fin 3).1)]; exact hpiv _ _
    have h2 : (spliceIdx 1 (pivotPrefix pivots 1 ⟨α.1, α.2⟩)
        (pivotSuffix pivots 1 ⟨β.1, β.2⟩) 2).1 = β.1 := by
      rw [spliceIdx_of_ge _ _ (by decide : 1 ≤ (2 : Fin 3).1)]; exact hpiv _ _
    rw [h0, h1, h2]
    by_cases h : α = β
    · subst h; rw [ite_eq_left (by simp), ite_eq_left rfl]
    · rw [ite_eq_right (fun h' ↦ h (Fin.ext h'.1)), ite_eq_right h]
  · have h0 : (spliceIdx 2 (pivotPrefix pivots 2 ⟨α.1, α.2⟩)
        (pivotSuffix pivots 2 ⟨β.1, β.2⟩) 0).1 = α.1 := by
      rw [spliceIdx_of_lt _ _ (by decide : (0 : Fin 3).1 < 2)]; exact hpiv _ _
    have h1 : (spliceIdx 2 (pivotPrefix pivots 2 ⟨α.1, α.2⟩)
        (pivotSuffix pivots 2 ⟨β.1, β.2⟩) 1).1 = α.1 := by
      rw [spliceIdx_of_lt _ _ (by decide : (1 : Fin 3).1 < 2)]; exact hpiv _ _
    have h2 : (spliceIdx 2 (pivotPrefix pivots 2 ⟨α.1, α.2⟩)
        (pivotSuffix pivots 2 ⟨β.1, β.2⟩) 2).1 = β.1 := by
      rw [spliceIdx_of_ge _ _ (by decide : 2 ≤ (2 : Fin 3).1)]; exact hpiv _ _
    rw [h0, h1, h2]
    by_cases h : α = β
    · subst h; rw [ite_eq_left (by simp), ite_eq_left rfl]
    · rw [ite_eq_right (fun h' ↦ h (Fin.ext h'.2)), ite_eq_right h]

private lemma unique_of_satisfiesSketchedCDE {d : ℕ} {n : Fin d → ℕ} {hd : 2 ≤ d}
    {r : Fin (d + 1) → ℕ} {hr0 : r 0 = 1} {hrd : r (Fin.last d) = 1}
    {m : (k : ℕ) → 0 < k → k < d → ℕ}
    {A : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < d) →
      Matrix (Fin (m k hk0 hkd)) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) ℝ}
    {B1 : Fin (n ⟨0, by omega⟩) → Fin (r ⟨1, by omega⟩) → ℝ}
    {Bmid : (k : ℕ) → (hk0 : 0 < k) → (hk1 : k + 1 < d) →
      Fin (m k hk0 (by omega)) → Fin (n ⟨k, by omega⟩) → Fin (r ⟨k + 1, by omega⟩) → ℝ}
    {Blast : Fin (m (d - 1) (by omega) (by omega)) → Fin (n ⟨d - 1, by omega⟩) → ℝ}
    (hAinj : ∀ k hk0 hkd, Function.Injective (A k hk0 hkd).mulVec)
    {H G : TTDecomposition d n r ℝ}
    (hH : SatisfiesSketchedCDE hd r hr0 hrd m A B1 Bmid Blast H)
    (hG : SatisfiesSketchedCDE hd r hr0 hrd m A B1 Bmid Blast G) : H = G := by
  obtain ⟨hH0, hHmid, hHlast⟩ := (satisfiesSketchedCDE_iff hd r hr0 hrd m A B1 Bmid Blast H).mp hH
  obtain ⟨hG0, hGmid, hGlast⟩ := (satisfiesSketchedCDE_iff hd r hr0 hrd m A B1 Bmid Blast G).mp hG
  ext p γ x α; rcases p with ⟨pval, hpval⟩
  by_cases hp0 : pval = 0
  · subst hp0
    have hγ : γ = ⟨0, hr0.symm ▸ Nat.zero_lt_one⟩ := Fin.ext (by
      have hc : (⟨0, hpval⟩ : Fin d).castSucc = 0 := Fin.ext rfl
      have h1 : r (⟨0, hpval⟩ : Fin d).castSucc = 1 := by rw [hc, hr0]
      have h2' : γ.1 < 1 := h1 ▸ γ.2
      change γ.1 = 0; omega)
    subst hγ; rw [hH0 x α, hG0 x α]
  · have hppos : 0 < pval := Nat.pos_of_ne_zero hp0
    by_cases hpl : pval + 1 < d
    · exact congr_fun (hAinj pval hppos hpval
        ((hHmid pval hppos hpl x α).trans (hGmid pval hppos hpl x α).symm)) γ
    · have hpval_eq : pval = d - 1 := by omega
      subst hpval_eq
      have hαpos : 0 < r (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ := by
        have hlast : (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ =
            Fin.last d := Fin.ext (show d - 1 + 1 = d by omega)
        rw [hlast, hrd]; exact Nat.zero_lt_one
      have hα : α = ⟨0, hαpos⟩ := Fin.ext (by
        have hlast : (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ = Fin.last d :=
          Fin.ext (show d - 1 + 1 = d by omega)
        have h3 : r (⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ : Fin d).succ = 1 := by
          rw [hlast, hrd]
        have h2' : α.1 < 1 := lt_of_lt_of_eq α.2 h3
        change α.1 = 0; omega)
      subst hα
      have heq : (A (d - 1) (by omega) (by omega)).mulVec
            (fun γ' ↦ H.cores ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ γ' x ⟨0, hαpos⟩) =
          (A (d - 1) (by omega) (by omega)).mulVec
            (fun γ' ↦ G.cores ⟨d - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ γ' x ⟨0, hαpos⟩) := by
        simpa using (hHlast x).trans (hGlast x).symm
      exact congr_fun (hAinj (d - 1) (by omega) (by omega) heq) γ

private lemma range_submatrix_eq_of_admitsTT_of_submatrix_eq_one
    {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {f : ((q : Fin d) → Fin (n q)) → ℝ}
    (hadm : AdmitsTTWithRanks r f) {k : ℕ} (hkd : k < d)
    (Ik : Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → PrefixIdx d n k)
    (Jk : Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → SuffixIdx d n k)
    (hsub : (prefixUnfolding f k).submatrix Ik Jk = 1) :
    LinearMap.range ((prefixUnfolding f k).submatrix id Jk).mulVecLin =
      LinearMap.range (prefixUnfolding f k).mulVecLin := by
  have hdet : IsUnit ((prefixUnfolding f k).submatrix Ik Jk).det := by
    rw [hsub, Matrix.det_one]; exact isUnit_one
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    classical
    have hJ_inj : Function.Injective Jk := fun a b hab ↦ by
      have hv : ((prefixUnfolding f k).submatrix Ik Jk) a a =
          ((prefixUnfolding f k).submatrix Ik Jk) a b := by simp [hab]
      rw [hsub, Matrix.one_apply_eq] at hv
      by_contra hne; rw [Matrix.one_apply_ne hne] at hv; exact one_ne_zero hv
    refine ⟨fun v ↦ if hv : ∃ η, Jk η = v then c hv.choose else 0, funext fun u ↦ ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image Jk Finset.univ))]
    · rw [Finset.sum_image (fun a _ b _ h ↦ hJ_inj h)]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      have hex : ∃ η', Jk η' = Jk η := ⟨η, rfl⟩
      simp only [hex, ↓reduceDIte, hJ_inj hex.choose_spec]
    · intro v _ hv
      have hnot : ¬ ∃ η, Jk η = v := by
        rintro ⟨η, rfl⟩; exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ η))
      simp [hnot]
  · rintro _ ⟨c, rfl⟩
    have hcur := prefixUnfolding_eq_curApprox_of_admitsTT hadm k hkd Ik Jk hdet
    refine ⟨Matrix.curCore (prefixUnfolding f k) Ik Jk *ᵥ
        ((prefixUnfolding f k).submatrix Ik id *ᵥ c), ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    have hEq : (prefixUnfolding f k).submatrix id Jk * Matrix.curCore (prefixUnfolding f k) Ik Jk *
        (prefixUnfolding f k).submatrix Ik id = prefixUnfolding f k := by
      simpa [Matrix.curApprox_def] using hcur
    rw [← Matrix.mul_assoc, hEq]

private lemma leftSketchMat_mul_submatrix_id
    {d : ℕ} {n : Fin d → ℕ} {f : ((q : Fin d) → Fin (n q)) → ℝ} {k m q : ℕ}
    (Ik : Fin m → PrefixIdx d n k) (Jk : Fin q → SuffixIdx d n k) :
    leftSketchMat (R := ℝ) Ik * (prefixUnfolding f k).submatrix id Jk =
      (prefixUnfolding f k).submatrix Ik Jk := by
  ext β α; classical
  simp only [Matrix.mul_apply, leftSketchMat_apply, Matrix.submatrix_apply, id_eq]
  have hterm : ∀ u : PrefixIdx d n k,
      ((have := Classical.decEq (PrefixIdx d n k)
        if Ik β = u then (1 : ℝ) else 0) * prefixUnfolding f k u (Jk α)) =
        if u = Ik β then prefixUnfolding f k (Ik β) (Jk α) else 0 := fun u ↦ by
    by_cases hu : u = Ik β
    · subst hu; simp
    · simp [hu, Ne.symm hu]
  simp_rw [hterm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Joint intended-domain non-vacuity witness (`d = 3`, `n = ![2, 2, 2]`, `r = ![1, 2, 2, 1]`)**:
for the GHZ/diagonal rank-`2` tensor `f(i₀, i₁, i₂) = 1` if `i₀ = i₁ = i₂` else `0` over `ℝ` with
pivots `x⁰ = (0, 0, 0)` and `x¹ = (1, 1, 1)`, the nested pivot tables `I_k, J_k` satisfy
`IsNestedPrefix`, `IsNestedSuffix`, unit intersection determinants `hdet`,
`ttciCores_interpolates_of_nested`, `eval_ttciCores_eq`, and
`sketchedCDE_exact_recovery_of_full_rank`. -/
theorem exists_ttrss_and_ttci_witness_fin_three :
    let n : Fin 3 → ℕ := ![2, 2, 2]
    let r : Fin 4 → ℕ := ![1, 2, 2, 1]
    let f : ((q : Fin 3) → Fin (n q)) → ℝ :=
      fun i ↦ if (i 0).1 = (i 1).1 ∧ (i 1).1 = (i 2).1 then 1 else 0
    have : NeZero (r 0) := ⟨by decide⟩
    have : NeZero (r (Fin.last 3)) := ⟨by decide⟩
    ∃ (I : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < 3) →
        Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → PrefixIdx 3 n k)
      (J : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < 3) →
        Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → SuffixIdx 3 n k),
      AdmitsTTWithRanks r f ∧
      (∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < 3),
        ∃ nestI : Fin (r ⟨k + 1, by omega⟩) → Fin (r ⟨k, by omega⟩) × Fin (n ⟨k, by omega⟩),
          IsNestedPrefix (n := n) (by omega) (I k hk0 (by omega))
            (I (k + 1) (Nat.succ_pos k) hk1) nestI) ∧
      (∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < 3),
        ∃ nestJ : Fin (r ⟨k, by omega⟩) → Fin (n ⟨k, by omega⟩) × Fin (r ⟨k + 1, by omega⟩),
          IsNestedSuffix (n := n) (by omega) (J k hk0 (by omega))
            (J (k + 1) (Nat.succ_pos k) hk1) nestJ) ∧
      (∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < 3),
        IsUnit ((prefixUnfolding f k).submatrix (I k hk0 hkd) (J k hk0 hkd)).det) ∧
      (ttciCores (by decide : 2 ≤ 3) f r I J).eval = f ∧
      ((∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < 3) (γ η : Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)),
        (ttciCores (by decide : 2 ≤ 3) f r I J).eval
          (spliceIdx k (I k hk0 hkd γ) (J k hk0 hkd η)) =
          f (spliceIdx k (I k hk0 hkd γ) (J k hk0 hkd η))) ∧
       (∀ (x : Fin (n ⟨0, by decide⟩)) (η : Fin (r ⟨1, by decide⟩)),
        (ttciCores (by decide : 2 ≤ 3) f r I J).eval
          (spliceIdx 1 ((prefixIdxOneEquiv (n := n) (by decide)).symm x)
            (J 1 Nat.zero_lt_one (by decide) η)) =
          f (spliceIdx 1 ((prefixIdxOneEquiv (n := n) (by decide)).symm x)
            (J 1 Nat.zero_lt_one (by decide) η))) ∧
       (∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < 3) (γ : Fin (r ⟨k, by omega⟩))
        (x : Fin (n ⟨k, by omega⟩)) (η : Fin (r ⟨k + 1, by omega⟩)),
        (ttciCores (by decide : 2 ≤ 3) f r I J).eval (spliceIdx (k + 1)
          ((prefixStepEquiv (n := n) k (by omega)).symm (I k hk0 (by omega) γ, x))
          (J (k + 1) (Nat.succ_pos k) hk1 η)) =
          f (spliceIdx (k + 1) ((prefixStepEquiv (n := n) k (by omega)).symm
            (I k hk0 (by omega) γ, x)) (J (k + 1) (Nat.succ_pos k) hk1 η))) ∧
       (∀ (γ : Fin (r ⟨2, by decide⟩)) (x : Fin (n ⟨2, by decide⟩)),
        (ttciCores (by decide : 2 ≤ 3) f r I J).eval
          (spliceIdx 2 (I 2 (by decide) (by decide) γ)
            ((suffixIdxLastEquiv (n := n) (by decide)).symm x)) =
          f (spliceIdx 2 (I 2 (by decide) (by decide) γ)
            ((suffixIdxLastEquiv (n := n) (by decide)).symm x)))) ∧
      ∃ (Φ : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < 3) →
          Matrix (PrefixIdx 3 n k) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) ℝ)
        (B1 : Fin (n ⟨0, by decide⟩) → Fin (r ⟨1, by decide⟩) → ℝ)
        (Bmid : (k : ℕ) → (hk0 : 0 < k) → (hk1 : k + 1 < 3) →
          Fin (r ⟨k, by omega⟩) → Fin (n ⟨k, by omega⟩) → Fin (r ⟨k + 1, by omega⟩) → ℝ)
        (Blast : Fin (r ⟨2, by decide⟩) → Fin (n ⟨2, by decide⟩) → ℝ)
        (A : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < 3) →
          Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩))
            (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) ℝ),
        (∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < 3),
          LinearMap.range (Φ k hk0 hkd).mulVecLin =
            LinearMap.range (prefixUnfolding f k).mulVecLin) ∧
        (∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < 3),
          Function.Injective (A k hk0 hkd).mulVec) ∧
        ∃! G : TTDecomposition 3 n r ℝ,
          SatisfiesSketchedCDE (by decide : 2 ≤ 3) r rfl rfl
            (fun k _ hkd ↦ r ⟨k, Nat.lt_succ_of_le hkd.le⟩) A B1 Bmid Blast G ∧
          G.eval = f := by
  intro n r f _ _
  let pivots : Fin 2 → (q : Fin 3) → Fin (n q) :=
    fun i q ↦ ⟨i.1, by have := i.2; fin_cases q <;> exact this⟩
  let I : (k : ℕ) → 0 < k → (hkd : k < 3) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → PrefixIdx 3 n k :=
    fun k _ hkd β ↦ pivotPrefix pivots k ⟨β.1, by
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl <;> exact β.2⟩
  let J : (k : ℕ) → 0 < k → (hkd : k < 3) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → SuffixIdx 3 n k :=
    fun k _ hkd η ↦ pivotSuffix pivots k ⟨η.1, by
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl <;> exact η.2⟩
  have hadm : AdmitsTTWithRanks r f := ghzTensor_admitsTT
  have hnestI : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < 3),
      ∃ nestI : Fin (r ⟨k + 1, by omega⟩) → Fin (r ⟨k, by omega⟩) × Fin (n ⟨k, by omega⟩),
        IsNestedPrefix (n := n) (by omega) (I k hk0 (by omega))
          (I (k + 1) (Nat.succ_pos k) hk1) nestI := fun k _ hk1 ↦ by
    obtain rfl : k = 1 := by omega
    refine ⟨fun γ ↦ (⟨γ.1, γ.2⟩, ⟨γ.1, γ.2⟩), fun γ ↦ (prefixStepEquiv (n := n) 1
      (by decide)).injective ?_⟩
    simp only [Equiv.apply_symm_apply]
    refine Prod.ext (funext fun ⟨q, hq⟩ ↦ ?_) rfl
    have hq0 : q = ⟨0, by decide⟩ := Fin.ext (show q.1 = 0 by omega)
    subst hq0; rfl
  have hnestJ : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < 3),
      ∃ nestJ : Fin (r ⟨k, by omega⟩) → Fin (n ⟨k, by omega⟩) × Fin (r ⟨k + 1, by omega⟩),
        IsNestedSuffix (n := n) (by omega) (J k hk0 (by omega))
          (J (k + 1) (Nat.succ_pos k) hk1) nestJ := fun k _ hk1 ↦ by
    obtain rfl : k = 1 := by omega
    refine ⟨fun α ↦ (⟨α.1, α.2⟩, ⟨α.1, α.2⟩), fun α ↦ (suffixStepEquiv (n := n) 1
      (by decide)).injective ?_⟩
    simp only [Equiv.apply_symm_apply]
    refine Prod.ext rfl (funext fun ⟨q, hq⟩ ↦ ?_)
    have hq2 : q = ⟨2, by decide⟩ := Fin.ext (show q.1 = 2 by have := q.2; omega)
    subst hq2; rfl
  have hsub_one : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < 3),
      ((prefixUnfolding f k).submatrix (I k hk0 hkd) (J k hk0 hkd)) = 1 :=
    fun k hk0 hkd ↦ ghzTensor_submatrix_eq_one pivots (fun _ _ ↦ rfl) k hk0 hkd
  have hdet : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < 3),
      IsUnit ((prefixUnfolding f k).submatrix (I k hk0 hkd) (J k hk0 hkd)).det :=
    fun k hk0 hkd ↦ by rw [hsub_one k hk0 hkd, Matrix.det_one]; exact isUnit_one
  let Φ : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < 3) →
      Matrix (PrefixIdx 3 n k) (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) ℝ :=
    fun k hk0 hkd ↦ (prefixUnfolding f k).submatrix id (J k hk0 hkd)
  have hrange : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < 3),
      LinearMap.range (Φ k hk0 hkd).mulVecLin = LinearMap.range (prefixUnfolding f k).mulVecLin :=
    fun k hk0 hkd ↦ range_submatrix_eq_of_admitsTT_of_submatrix_eq_one hadm hkd
      (I k hk0 hkd) (J k hk0 hkd) (hsub_one k hk0 hkd)
  let B1 : Fin (n ⟨0, by decide⟩) → Fin (r ⟨1, by decide⟩) → ℝ :=
    fun x α ↦ Φ 1 Nat.zero_lt_one (by decide) ((prefixIdxOneEquiv (n := n) (by decide)).symm x) α
  let Bmid : (k : ℕ) → (hk0 : 0 < k) → (hk1 : k + 1 < 3) →
      Fin (r ⟨k, by omega⟩) → Fin (n ⟨k, by omega⟩) → Fin (r ⟨k + 1, by omega⟩) → ℝ :=
    fun k hk0 hk1 β x α ↦ ∑ u : PrefixIdx 3 n k, leftSketchMat (R := ℝ) (I k hk0 (by omega)) β u *
      Φ (k + 1) (Nat.succ_pos k) hk1 ((prefixStepEquiv (n := n) k (by omega)).symm (u, x)) α
  let Blast : Fin (r ⟨2, by decide⟩) → Fin (n ⟨2, by decide⟩) → ℝ := fun β x ↦
    ∑ u : PrefixIdx 3 n 2, leftSketchMat (R := ℝ) (I 2 (by decide) (by decide)) β u *
      prefixUnfolding f 2 u ((suffixIdxLastEquiv (n := n) (by decide)).symm x)
  let A : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < 3) →
      Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩))
        (Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)) ℝ := fun k _ _ ↦ match k with
    | 1 => Matrix.of fun β₁ α ↦
        B1 ((prefixIdxOneEquiv (n := n) (by decide)) (I 1 Nat.zero_lt_one (by decide) β₁)) α
    | 2 => systemMat (stepSketch (R := ℝ) (by decide : 1 < 3)
        (I 1 (by decide) (by decide)) (I 2 (by decide) (by decide)))
        (Bmid 1 (by decide) (by decide))
  have hI_inj : ∀ k hk0 hkd, Function.Injective (I k hk0 hkd) := fun k hk0 _ a b hab ↦ by
    have hv := congrArg (fun z ↦ (z ⟨⟨0, by decide⟩, hk0⟩).1) hab
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl <;>
      exact Fin.ext (by simpa [I, pivots] using hv)
  have hI_nested : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < 3) (β : Fin (r ⟨k + 1, by omega⟩)),
      (prefixStepEquiv (n := n) k (by omega) (I (k + 1) (Nat.succ_pos k) hk1 β)).1 ∈
        Set.range (I k hk0 (by omega)) := fun k hk0 hk1 β ↦ by
    obtain ⟨nestI, hnest⟩ := hnestI k hk0 hk1; exact ⟨(nestI β).1, by simp [hnest β]⟩
  have hrec := sketchedCDE_exact_recovery_of_full_rank (hd := (by decide : 2 ≤ 3)) f r rfl rfl
    (fun k _ hkd ↦ r ⟨k, Nat.lt_succ_of_le hkd.le⟩) I hI_inj hI_nested Φ hrange B1 (fun _ _ ↦ rfl)
    Bmid (fun _ _ _ _ _ _ ↦ rfl) Blast (fun _ _ ↦ rfl) A rfl
    (fun k _ hk1 ↦ by obtain rfl : k = 1 := (by omega); rfl)
  have hAinj : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < 3), Function.Injective (A k hk0 hkd).mulVec :=
    fun k hk0 hkd ↦ by
      rw [hrec.1 k hk0 hkd, leftSketchMat_mul_submatrix_id]
      exact Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det _).mpr (hdet k hk0 hkd))
  obtain ⟨G, hGprop, _⟩ := hrec.2.2 hAinj
  exact ⟨I, J, hadm, hnestI, hnestJ, hdet, eval_ttciCores_eq f r hadm I J hdet,
    ttciCores_interpolates_of_nested (hd := (by decide : 2 ≤ 3)) f r rfl rfl
      I J hnestI hnestJ hdet,
    Φ, B1, Bmid, Blast, A, hrange, hAinj,
    ⟨G, ⟨hGprop.1, hGprop.2.2.1⟩, fun H hH ↦ unique_of_satisfiesSketchedCDE hAinj hH.1 hGprop.1⟩⟩

/-- **Sharp non-low-rank TT-CI interpolation witness (`d = 3`, `n = ![2, 2, 2]`,
`r = ![1, 1, 1, 1]`)**: for the rank-`2` GHZ tensor `f(i₀, i₁, i₂) = 1` iff `i₀ = i₁ = i₂` and the
single nested pivot `(0, 0, 0)`, `f` does not admit TT rank `1` (`¬ AdmitsTTWithRanks r f`,
`¬ HasTTRank r f`) and `(ttciCores ...).eval ≠ f` globally, yet `ttciCores` interpolates `f`
exactly on every skeleton entry, first-mode fiber, interior cross fiber, and last-mode fiber. -/
theorem exists_non_lowRank_ttci_interpolation_witness :
    let n : Fin 3 → ℕ := ![2, 2, 2]
    let r : Fin 4 → ℕ := ![1, 1, 1, 1]
    let f : ((q : Fin 3) → Fin (n q)) → ℝ :=
      fun i ↦ if (i 0).1 = (i 1).1 ∧ (i 1).1 = (i 2).1 then 1 else 0
    have : NeZero (r 0) := ⟨by decide⟩
    have : NeZero (r (Fin.last 3)) := ⟨by decide⟩
    ∃ (I : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < 3) →
        Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → PrefixIdx 3 n k)
      (J : (k : ℕ) → (hk0 : 0 < k) → (hkd : k < 3) →
        Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → SuffixIdx 3 n k),
      ¬ AdmitsTTWithRanks r f ∧ ¬ HasTTRank r f ∧
      (∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < 3),
        ∃ nestI : Fin (r ⟨k + 1, by omega⟩) → Fin (r ⟨k, by omega⟩) × Fin (n ⟨k, by omega⟩),
          IsNestedPrefix (n := n) (by omega) (I k hk0 (by omega))
            (I (k + 1) (Nat.succ_pos k) hk1) nestI) ∧
      (∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < 3),
        ∃ nestJ : Fin (r ⟨k, by omega⟩) → Fin (n ⟨k, by omega⟩) × Fin (r ⟨k + 1, by omega⟩),
          IsNestedSuffix (n := n) (by omega) (J k hk0 (by omega))
            (J (k + 1) (Nat.succ_pos k) hk1) nestJ) ∧
      (∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < 3),
        IsUnit ((prefixUnfolding f k).submatrix (I k hk0 hkd) (J k hk0 hkd)).det) ∧
      (ttciCores (by decide : 2 ≤ 3) f r I J).eval ≠ f ∧
      (∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < 3) (γ η : Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩)),
        (ttciCores (by decide : 2 ≤ 3) f r I J).eval
          (spliceIdx k (I k hk0 hkd γ) (J k hk0 hkd η)) =
          f (spliceIdx k (I k hk0 hkd γ) (J k hk0 hkd η))) ∧
      (∀ (x : Fin (n ⟨0, by decide⟩)) (η : Fin (r ⟨1, by decide⟩)),
        (ttciCores (by decide : 2 ≤ 3) f r I J).eval
          (spliceIdx 1 ((prefixIdxOneEquiv (n := n) (by decide)).symm x)
            (J 1 Nat.zero_lt_one (by decide) η)) =
          f (spliceIdx 1 ((prefixIdxOneEquiv (n := n) (by decide)).symm x)
            (J 1 Nat.zero_lt_one (by decide) η))) ∧
      (∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < 3) (γ : Fin (r ⟨k, by omega⟩))
        (x : Fin (n ⟨k, by omega⟩)) (η : Fin (r ⟨k + 1, by omega⟩)),
        (ttciCores (by decide : 2 ≤ 3) f r I J).eval (spliceIdx (k + 1)
          ((prefixStepEquiv (n := n) k (by omega)).symm (I k hk0 (by omega) γ, x))
          (J (k + 1) (Nat.succ_pos k) hk1 η)) =
          f (spliceIdx (k + 1) ((prefixStepEquiv (n := n) k (by omega)).symm
            (I k hk0 (by omega) γ, x)) (J (k + 1) (Nat.succ_pos k) hk1 η))) ∧
      (∀ (γ : Fin (r ⟨2, by decide⟩)) (x : Fin (n ⟨2, by decide⟩)),
        (ttciCores (by decide : 2 ≤ 3) f r I J).eval
          (spliceIdx 2 (I 2 (by decide) (by decide) γ)
            ((suffixIdxLastEquiv (n := n) (by decide)).symm x)) =
          f (spliceIdx 2 (I 2 (by decide) (by decide) γ)
            ((suffixIdxLastEquiv (n := n) (by decide)).symm x))) := by
  intro n r f _ _
  have hr1 : ∀ m : Fin 4, r m = 1 := fun m ↦ by fin_cases m <;> rfl
  have hn2 : ∀ q : Fin 3, n q = 2 := fun q ↦ by fin_cases q <;> rfl
  let p0 : (q : Fin 3) → Fin (n q) := fun q ↦ ⟨0, by rw [hn2 q]; decide⟩
  let I : (k : ℕ) → 0 < k → (hkd : k < 3) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → PrefixIdx 3 n k := fun k _ _ _ q ↦ p0 q.1
  let J : (k : ℕ) → 0 < k → (hkd : k < 3) →
      Fin (r ⟨k, Nat.lt_succ_of_le hkd.le⟩) → SuffixIdx 3 n k := fun k _ _ _ q ↦ p0 q.1
  have hnestI : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < 3),
      ∃ nestI : Fin (r ⟨k + 1, by omega⟩) → Fin (r ⟨k, by omega⟩) × Fin (n ⟨k, by omega⟩),
        IsNestedPrefix (n := n) (by omega) (I k hk0 (by omega))
          (I (k + 1) (Nat.succ_pos k) hk1) nestI := fun k hk0 hk1 ↦ by
    have hk1' : k = 1 := by omega
    subst hk1'
    refine ⟨fun _ ↦ (⟨0, by rw [hr1]; decide⟩, ⟨0, by rw [hn2]; decide⟩), fun γ ↦ ?_⟩
    apply (prefixStepEquiv (n := n) 1 (by decide)).injective
    simp only [Equiv.apply_symm_apply]
    refine Prod.ext (funext fun ⟨q, hq⟩ ↦ ?_) rfl
    have hq0 : q = ⟨0, by decide⟩ := Fin.ext (show q.1 = 0 by omega); subst hq0; rfl
  have hnestJ : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < 3),
      ∃ nestJ : Fin (r ⟨k, by omega⟩) → Fin (n ⟨k, by omega⟩) × Fin (r ⟨k + 1, by omega⟩),
        IsNestedSuffix (n := n) (by omega) (J k hk0 (by omega))
          (J (k + 1) (Nat.succ_pos k) hk1) nestJ := fun k hk0 hk1 ↦ by
    have hk1' : k = 1 := by omega
    subst hk1'
    refine ⟨fun _ ↦ (⟨0, by rw [hn2]; decide⟩, ⟨0, by rw [hr1]; decide⟩), fun α ↦ ?_⟩
    apply (suffixStepEquiv (n := n) 1 (by decide)).injective
    simp only [Equiv.apply_symm_apply]
    refine Prod.ext rfl (funext fun ⟨q, hq⟩ ↦ ?_)
    have hq2 : q = ⟨2, by decide⟩ := Fin.ext (show q.1 = 2 by have := q.2; omega); subst hq2; rfl
  have hdet : ∀ (k : ℕ) (hk0 : 0 < k) (hkd : k < 3),
      IsUnit ((prefixUnfolding f k).submatrix (I k hk0 hkd) (J k hk0 hkd)).det := by
    intro k hk0 hkd
    have hsub : ((prefixUnfolding f k).submatrix (I k hk0 hkd) (J k hk0 hkd)) = 1 := by
      ext α β
      have hα : α.1 = 0 := by have h := hr1 ⟨k, Nat.lt_succ_of_le hkd.le⟩; have := α.2; omega
      have hβ : β.1 = 0 := by have h := hr1 ⟨k, Nat.lt_succ_of_le hkd.le⟩; have := β.2; omega
      have hαβ : α = β := Fin.ext (hα.trans hβ.symm); subst hαβ
      have hs : spliceIdx k (I k hk0 hkd α) (J k hk0 hkd α) = p0 := funext fun q ↦ by
        by_cases hq : q.1 < k
        · rw [spliceIdx_of_lt _ _ hq]
        · rw [spliceIdx_of_ge _ _ (Nat.le_of_not_lt hq)]
      simp only [Matrix.submatrix_apply, prefixUnfolding_apply, Matrix.one_apply_eq, hs, f]
      simp [p0]
    rw [hsub, Matrix.det_one]; exact isUnit_one
  have hne : (ttciCores (by decide : 2 ≤ 3) f r I J).eval ≠ f := fun heq ↦ by
    let i1 : (q : Fin 3) → Fin (n q) := fun q ↦ ⟨1, by rw [hn2 q]; decide⟩
    have hval := congr_fun heq i1
    have hf1 : f i1 = 1 := by simp [f, i1]
    have hT0 : (ttciCores (by decide : 2 ≤ 3) f r I J).eval i1 = 0 := by
      rw [TTDecomposition.eval_eq_first_core]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      have h0 : (ttciCores (by decide : 2 ≤ 3) f r I J).cores ⟨0, by decide⟩
          ⟨0, NeZero.pos (r 0)⟩ (i1 ⟨0, by decide⟩) β = 0 := by
        rw [ttciCores_cores_zero]
        have ha : (spliceIdx 1 ((prefixIdxOneEquiv (n := n) (by decide)).symm (i1 0))
            (J 1 Nat.zero_lt_one (by decide) β) 0).1 = 1 := by
          rw [spliceIdx_of_lt _ _ (by decide : (0 : Fin 3).1 < 1)]; rfl
        have hb : (spliceIdx 1 ((prefixIdxOneEquiv (n := n) (by decide)).symm (i1 0))
            (J 1 Nat.zero_lt_one (by decide) β) 1).1 = 0 := by
          rw [spliceIdx_of_ge _ _ (by decide : 1 ≤ (1 : Fin 3).1)]
        dsimp only [f]
        rw [show (i1 ⟨0, by decide⟩) = i1 0 from rfl, ha, hb]; norm_num
      have h0' : (ttciCores (by decide : 2 ≤ 3) f r I J).cores 0
          ⟨0, NeZero.pos (r 0)⟩ (i1 0) β = 0 := h0
      rw [h0', zero_mul]
    rw [hT0, hf1] at hval; exact zero_ne_one hval
  have hnotAdm : ¬ AdmitsTTWithRanks r f :=
    fun hadm ↦ hne (eval_ttciCores_eq f r hadm I J hdet)
  have hnotTT : ¬ HasTTRank r f := fun htt ↦ by
    let pivots : Fin 2 → (q : Fin 3) → Fin (n q) :=
      fun i q ↦ ⟨i.1, by have := i.2; fin_cases q <;> exact this⟩
    have hsub := ghzTensor_submatrix_eq_one pivots (fun _ _ ↦ rfl) 1 (by decide) (by decide)
    have hrank_le : 2 ≤ (prefixUnfolding f 1).rank := by
      calc 2 = Fintype.card (Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) ⟨1, by decide⟩)) := by
            rw [Fintype.card_fin]; rfl
        _ = (1 : Matrix (Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) ⟨1, by decide⟩))
            (Fin ((![1, 2, 2, 1] : Fin 4 → ℕ) ⟨1, by decide⟩)) ℝ).rank := Matrix.rank_one.symm
        _ ≤ (prefixUnfolding f 1).rank := by rw [← hsub]; exact Matrix.rank_submatrix_le _ _ _
    have hrank1 : (prefixUnfolding f 1).rank = 1 := by simpa [r] using htt.2.2 ⟨1, by decide⟩
    omega
  exact ⟨I, J, hnotAdm, hnotTT, hnestI, hnestJ, hdet, hne,
    ttciCores_interpolates_of_nested (hd := (by decide : 2 ≤ 3)) f r rfl rfl
      I J hnestI hnestJ hdet⟩

end Witnesses

end Papers.arxiv_2501_06300
