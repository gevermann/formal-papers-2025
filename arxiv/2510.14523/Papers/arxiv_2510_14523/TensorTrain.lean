module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliezer da Silva, Arto Klami, Diego
   Mesquita, Iñigo Urteaga, "On the Identifiability of Tensor Ranks via Prior Predictive
   Matching", arXiv:2510.14523 (v2), https://arxiv.org/abs/2510.14523. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14523.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tensor Train Model: Moments, Monomial Formula, and True Identifiability Laws

Formalizes the Tensor Train (TT) model definition, general monomial formula, and valid
identifiability identities from Section 4.2, Appendix A.3, and Appendix B.1 of
*On the Identifiability of Tensor Ranks via Prior Predictive Matching* (`arXiv:2510.14523v2`):

* Canonical Tensor Train decomposition (`ttBondProfile`, `ttCores`, `ttRate`) via
  `TensorTrain.TTDecomposition` and its equivalence with `rateOfFactors`
  (`ttRate_eq_rateOfFactors`).
* General TT pure-term monomial formula (`prop_TT_monomial_rate`, `prop_TT_monomial_obs`,
  Proposition `prop:TT-monomial` / Eq. `eq:TT-vS-monomial`) and rank-exponent ratio algebra
  (`ttMonomial_div_eq_of_insert`, `ttMonomial_ratio_eq_rank`, `ttMonomial_ratio_eq_rank_div`,
  `tt_obsPureTerm_singleton`, `tt_obsPureTerm_pair`, `tt_obsPureTerm_triple`).

All valid identifiability theorems, exact evaluations of erroneous claims, and sharp repairs
live in `Papers.arxiv_2510_14523.TensorTrainRepairs`; concrete `StandardBorelSpace`
disproofs and the joint non-vacuity witness live in
`Papers.arxiv_2510_14523.TensorTrainWitness`.
-/

public section

namespace Papers.arxiv_2510_14523

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### 1. Canonical Tensor-Train Decomposition and Rate Tensor -/

section TTModel

/-- Open-chain TT bond-rank profile `Fin (M + 1) → ℕ` sending `0 ↦ 1`, `M ↦ 1`, and
interior index `k` (`1 ≤ k < M`) to `r ⟨k - 1, _⟩`. -/
def ttBondProfile {M : ℕ} (r : Fin (M - 1) → ℕ) (k : Fin (M + 1)) : ℕ :=
  if _ : k.1 = 0 then 1
  else if _ : k.1 = M then 1
  else r ⟨k.1 - 1, by omega⟩

theorem ttBondProfile_def {M : ℕ} (r : Fin (M - 1) → ℕ) (k : Fin (M + 1)) :
    ttBondProfile r k =
      if _ : k.1 = 0 then 1
      else if _ : k.1 = M then 1
      else r ⟨k.1 - 1, by omega⟩ := by rfl

@[simp, grind =]
theorem ttBondProfile_zero {M : ℕ} (r : Fin (M - 1) → ℕ) : ttBondProfile r 0 = 1 := by
  simp [ttBondProfile_def]

@[simp, grind =]
theorem ttBondProfile_last {M : ℕ} (r : Fin (M - 1) → ℕ) :
    ttBondProfile r (Fin.last M) = 1 := by
  simp [ttBondProfile_def]

@[simp, grind =]
theorem ttBondProfile_succ_castSucc {M : ℕ} (r : Fin (M - 1) → ℕ) (ℓ : Fin (M - 1)) :
    ttBondProfile r ⟨ℓ.1 + 1, by omega⟩ = r ℓ := by
  have h2 : (⟨ℓ.1 + 1, by omega⟩ : Fin (M + 1)).1 ≠ M := by dsimp; omega
  simp [ttBondProfile_def, h2]

theorem ttBondProfile_castSucc_zero {M : ℕ} (r : Fin (M - 1) → ℕ) (p : Fin M)
    (hp0 : p.1 = 0) : ttBondProfile r p.castSucc = 1 := by
  rw [show p.castSucc = 0 from Fin.ext hp0, ttBondProfile_zero]

theorem ttBondProfile_castSucc_eq {M : ℕ} (r : Fin (M - 1) → ℕ) (p : Fin M)
    (hp0 : p.1 ≠ 0) : ttBondProfile r p.castSucc = r ⟨p.1 - 1, by omega⟩ := by
  have h1 : (p.castSucc : Fin (M + 1)).1 ≠ 0 := by simpa using hp0
  have h2 : (p.castSucc : Fin (M + 1)).1 ≠ M := by simp only [Fin.val_castSucc]; omega
  simp only [ttBondProfile_def, h1, h2, ↓reduceDIte]; rfl

theorem ttBondProfile_succ_last {M : ℕ} (r : Fin (M - 1) → ℕ) (p : Fin M)
    (hpM : p.1 + 1 = M) : ttBondProfile r p.succ = 1 := by
  rw [show p.succ = Fin.last M from Fin.ext hpM, ttBondProfile_last]

theorem ttBondProfile_succ_eq {M : ℕ} (r : Fin (M - 1) → ℕ) (p : Fin M)
    (hpM : p.1 + 1 ≠ M) : ttBondProfile r p.succ = r ⟨p.1, by omega⟩ := by
  have h1 : (p.succ : Fin (M + 1)).1 ≠ 0 := by simp
  have h2 : (p.succ : Fin (M + 1)).1 ≠ M := by simpa using hpM
  simp only [ttBondProfile_def, h1, h2, ↓reduceDIte]; rfl

instance instNeZeroTtBondProfileZero {M : ℕ} (r : Fin (M - 1) → ℕ) :
    NeZero (ttBondProfile r 0) := ⟨by simp⟩

instance instNeZeroTtBondProfileLast {M : ℕ} (r : Fin (M - 1) → ℕ) :
    NeZero (ttBondProfile r (Fin.last M)) := ⟨by simp⟩

/-- Index set for entries of TT core `p`: left bond × physical index × right bond. -/
abbrev TTCoreIdx {M : ℕ} (r : Fin (M - 1) → ℕ) (N : Fin M → ℕ) (p : Fin M) : Type :=
  Fin (ttBondProfile r p.castSucc) × Fin (N p) × Fin (ttBondProfile r p.succ)

/-- Tuple of all `M - 1` internal TT bond indices. -/
abbrev TTBondTuple {M : ℕ} (r : Fin (M - 1) → ℕ) : Type :=
  (ℓ : Fin (M - 1)) → Fin (r ℓ)

/-- Factor-index projection `idxMap` for the TT model, mapping multi-index `i` and internal
bond tuple `β` to the triple `(α_{p-1}, i_p, α_p)` indexing core `p`. -/
def ttIdxMap {M : ℕ} (r : Fin (M - 1) → ℕ) (N : Fin M → ℕ) (p : Fin M)
    (i : TensorIndex N) (β : TTBondTuple r) : TTCoreIdx r N p :=
  (if hp0 : p.1 = 0 then ⟨0, by rw [ttBondProfile_castSucc_zero r p hp0]; exact zero_lt_one⟩
   else Fin.cast (ttBondProfile_castSucc_eq r p hp0).symm (β ⟨p.1 - 1, by omega⟩),
   i p,
   if hpM : p.1 + 1 = M then ⟨0, by rw [ttBondProfile_succ_last r p hpM]; exact zero_lt_one⟩
   else Fin.cast (ttBondProfile_succ_eq r p hpM).symm (β ⟨p.1, by omega⟩))

theorem ttIdxMap_def {M : ℕ} (r : Fin (M - 1) → ℕ) (N : Fin M → ℕ) (p : Fin M)
    (i : TensorIndex N) (β : TTBondTuple r) :
    ttIdxMap r N p i β =
      (if hp0 : p.1 = 0 then ⟨0, by rw [ttBondProfile_castSucc_zero r p hp0]; exact zero_lt_one⟩
       else Fin.cast (ttBondProfile_castSucc_eq r p hp0).symm (β ⟨p.1 - 1, by omega⟩),
       i p,
       if hpM : p.1 + 1 = M then ⟨0, by rw [ttBondProfile_succ_last r p hpM]; exact zero_lt_one⟩
       else Fin.cast (ttBondProfile_succ_eq r p hpM).symm (β ⟨p.1, by omega⟩)) := by rfl

theorem ttIdxMap_eq_iff {M : ℕ} {r : Fin (M - 1) → ℕ} {N : Fin M → ℕ}
    {p : Fin M} {i j : TensorIndex N} {β β' : TTBondTuple r} :
    ttIdxMap r N p i β = ttIdxMap r N p j β' ↔
      i p = j p ∧
      (∀ hp0 : 0 < p.1, β ⟨p.1 - 1, by omega⟩ = β' ⟨p.1 - 1, by omega⟩) ∧
      (∀ hpM : p.1 + 1 < M, β ⟨p.1, by omega⟩ = β' ⟨p.1, by omega⟩) := by
  rw [ttIdxMap_def, ttIdxMap_def, Prod.ext_iff, Prod.ext_iff]
  refine ⟨fun ⟨hL, hM, hR⟩ ↦ ⟨hM, fun hp0 ↦ ?_, fun hpM ↦ ?_⟩, fun ⟨hM, hL, hR⟩ ↦ ⟨?_, hM, ?_⟩⟩
  · simp only [Nat.ne_of_gt hp0, ↓reduceDIte] at hL
    exact Fin.ext (by simpa using congrArg Fin.val hL)
  · simp only [Nat.ne_of_lt hpM, ↓reduceDIte] at hR
    exact Fin.ext (by simpa using congrArg Fin.val hR)
  · by_cases hp0 : p.1 = 0
    · simp [hp0]
    · simp only [hp0, ↓reduceDIte]
      exact Fin.ext (by simpa using congrArg Fin.val (hL (Nat.pos_of_ne_zero hp0)))
  · by_cases hpM : p.1 + 1 = M
    · simp [hpM]
    · simp only [hpM, ↓reduceDIte]
      exact Fin.ext (by simpa using congrArg Fin.val (hR (by omega)))

/-- Canonical `TensorTrain.TTDecomposition` built from random core entries `θ` at sample `ω`. -/
def ttCores {Ω : Type*} {M : ℕ} {N : Fin M → ℕ} {r : Fin (M - 1) → ℕ}
    (θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ) (ω : Ω) :
    TensorTrain.TTDecomposition M N (ttBondProfile r) ℝ where
  cores p α s β := θ p (α, s, β) ω

theorem ttCores_def {Ω : Type*} {M : ℕ} {N : Fin M → ℕ} {r : Fin (M - 1) → ℕ}
    (θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ) (ω : Ω) :
    (ttCores θ ω).cores = fun p α s β ↦ θ p (α, s, β) ω := by rfl

@[simp, grind =]
theorem ttCores_apply {Ω : Type*} {M : ℕ} {N : Fin M → ℕ} {r : Fin (M - 1) → ℕ}
    (θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ) (ω : Ω) (p : Fin M)
    (α : Fin (ttBondProfile r p.castSucc)) (s : Fin (N p)) (β : Fin (ttBondProfile r p.succ)) :
    (ttCores θ ω).cores p α s β = θ p (α, s, β) ω := by rfl

/-- Tensor-Train rate tensor defined via `TensorTrain.TTDecomposition.eval`. -/
def ttRate {Ω : Type*} {M : ℕ} {N : Fin M → ℕ} {r : Fin (M - 1) → ℕ}
    (θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ) (i : TensorIndex N) (ω : Ω) : ℝ :=
  (ttCores θ ω).eval i

theorem ttRate_def {Ω : Type*} {M : ℕ} {N : Fin M → ℕ} {r : Fin (M - 1) → ℕ}
    (θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ) (i : TensorIndex N) (ω : Ω) :
    ttRate θ i ω = (ttCores θ ω).eval i := by rfl

private abbrev ttFin0 {M : ℕ} (r : Fin (M - 1) → ℕ) (h : 0 < M + 1) :
    Fin (ttBondProfile r ⟨0, h⟩) :=
  ⟨0, by rw [show (⟨0, h⟩ : Fin (M + 1)) = 0 from rfl, ttBondProfile_zero]; exact zero_lt_one⟩

private def ttPrefixLeft {M : ℕ} (r : Fin (M - 1) → ℕ) (k : ℕ)
    (β : (ℓ : {ℓ : Fin (M - 1) // ℓ.1 + 1 < k}) → Fin (r ℓ.1)) (p : {p : Fin M // p.1 < k}) :
    Fin (ttBondProfile r p.1.castSucc) :=
  if hp0 : p.1.1 = 0 then ⟨0, by rw [ttBondProfile_castSucc_zero r p.1 hp0]; exact zero_lt_one⟩
  else Fin.cast (ttBondProfile_castSucc_eq r p.1 hp0).symm
    (β ⟨⟨p.1.1 - 1, by have := p.1.2; omega⟩, by dsimp; have := p.2; omega⟩)

private def ttPrefixRight {M : ℕ} (r : Fin (M - 1) → ℕ) (k : ℕ) (hk : k ≤ M)
    (γ : Fin (ttBondProfile r ⟨k, Nat.lt_succ_of_le hk⟩))
    (β : (ℓ : {ℓ : Fin (M - 1) // ℓ.1 + 1 < k}) → Fin (r ℓ.1)) (p : {p : Fin M // p.1 < k}) :
    Fin (ttBondProfile r p.1.succ) :=
  if hpk : p.1.1 + 1 = k then
    Fin.cast (congrArg (ttBondProfile r) (Fin.ext (by simp [hpk]))) γ
  else
    Fin.cast (ttBondProfile_succ_eq r p.1 (by have := p.2; omega)).symm
      (β ⟨⟨p.1.1, by have := p.2; omega⟩, by dsimp; have := p.2; omega⟩)

@[instance_reducible]
private def ttBondLT_unique {M k : ℕ} (hk : k ≤ 1) (r : Fin (M - 1) → ℕ) :
    Unique ((ℓ : {ℓ : Fin (M - 1) // ℓ.1 + 1 < k}) → Fin (r ℓ.1)) :=
  ⟨⟨fun ℓ ↦ False.elim (by have := ℓ.2; omega)⟩,
   fun _ ↦ funext fun ℓ ↦ False.elim (by have := ℓ.2; omega)⟩

private lemma ttCores_prefixMat_eq {Ω : Type*} {M : ℕ} {N : Fin M → ℕ} {r : Fin (M - 1) → ℕ}
    (θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ) (i : TensorIndex N) (ω : Ω) :
    ∀ (k : ℕ) (hk : k ≤ M) (γ : Fin (ttBondProfile r ⟨k, Nat.lt_succ_of_le hk⟩)),
      (ttCores θ ω).prefixMat k hk i (ttFin0 r (Nat.zero_lt_succ M)) γ =
        ∑ β : (ℓ : {ℓ : Fin (M - 1) // ℓ.1 + 1 < k}) → Fin (r ℓ.1),
          ∏ p : {p : Fin M // p.1 < k},
            θ p.1 (ttPrefixLeft r k β p, i p.1, ttPrefixRight r k hk γ β p) ω := by
  intro k; induction k with
  | zero =>
    intro hk γ; rw [TensorTrain.TTDecomposition.prefixMat_zero]
    have hγ : ttFin0 r (Nat.zero_lt_succ M) = γ := Fin.ext (by
      have h1 : ttBondProfile r ⟨0, Nat.lt_succ_of_le hk⟩ = 1 := ttBondProfile_zero r
      have h2 := γ.2; dsimp [ttFin0]; omega)
    rw [Matrix.one_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hγ)]
    have : IsEmpty {p : Fin M // p.1 < 0} := ⟨fun p ↦ by have := p.2; omega⟩
    have := ttBondLT_unique (Nat.zero_le 1) r; simp
  | succ k ih =>
    intro hk γ; rw [TensorTrain.TTDecomposition.prefixMat_succ]
    by_cases hk0 : k = 0
    · subst hk0
      rw [TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_mul,
        TensorTrain.TTDecomposition.slice_apply, ttCores_apply]
      have := ttBondLT_unique le_rfl r; rw [Fintype.sum_unique]
      let heq1 : {p : Fin M // p.1 < 1} ≃ Fin 1 :=
        ⟨fun _ ↦ 0, fun _ ↦ ⟨⟨0, hk⟩, Nat.zero_lt_one⟩,
         fun p ↦ Subtype.ext (Fin.ext (by change (0 : ℕ) = p.1.1; have := p.2; omega)),
         fun x ↦ Fin.ext (by change (0 : ℕ) = x.1; have := x.2; omega)⟩
      rw [Fintype.prod_equiv heq1 _ (fun _ ↦ θ ⟨0, hk⟩ (ttFin0 r _, i ⟨0, hk⟩, γ) ω) (fun p ↦ ?_)]
      · simp
      · have hp_eq : p = ⟨⟨0, hk⟩, Nat.zero_lt_one⟩ :=
          Subtype.ext (Fin.ext (by change p.1.1 = 0; have := p.2; omega))
        subst hp_eq; simp [ttPrefixLeft, ttPrefixRight]; congr 1
    · rw [Matrix.mul_apply]
      have hbk : ttBondProfile r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ =
          r ⟨k - 1, by omega⟩ := by
        have h1 : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (M + 1)).1 ≠ 0 := by
          simpa using hk0
        have h2 : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (M + 1)).1 ≠ M := by
          dsimp; omega
        simp [ttBondProfile_def, h1, h2]
      rw [← (finCongr hbk).symm.sum_comp (g := fun j ↦
        (ttCores θ ω).prefixMat k (Nat.le_of_succ_le hk) i (ttFin0 r _) j *
          ((ttCores θ ω).slice ⟨k, hk⟩ (i ⟨k, hk⟩)) j γ)]
      simp_rw [ih (Nat.le_of_succ_le hk), TensorTrain.TTDecomposition.slice_apply, ttCores_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      let eK : ((ℓ : {ℓ : Fin (M - 1) // ℓ.1 + 1 < k + 1}) → Fin (r ℓ.1)) ≃
          ((ℓ : {ℓ : Fin (M - 1) // ℓ.1 + 1 < k}) → Fin (r ℓ.1)) ×
            Fin (r ⟨k - 1, by omega⟩) :=
        { toFun := fun β ↦ (fun ℓ ↦ β ⟨ℓ.1, by have := ℓ.2; omega⟩,
            β ⟨⟨k - 1, by omega⟩, by dsimp; omega⟩)
          invFun := fun p ℓ ↦
            if hlt : ℓ.1.1 + 1 < k then p.1 ⟨ℓ.1, hlt⟩
            else Fin.cast (congrArg r (Fin.ext (by have := ℓ.2; dsimp; omega))) p.2
          left_inv := fun β ↦ funext fun ℓ ↦ by
            by_cases hlt : ℓ.1.1 + 1 < k
            · simp [hlt]
            · have hℓ' : (⟨⟨k - 1, by omega⟩, by dsimp; omega⟩ :
                  {ℓ : Fin (M - 1) // ℓ.1 + 1 < k + 1}) = ℓ :=
                Subtype.ext (Fin.ext (by have := ℓ.2; dsimp; omega))
              simp only [hlt, ↓reduceDIte]
              exact Fin.ext (by rw [Fin.val_cast]; exact congrArg (fun x ↦ (β x).1) hℓ')
          right_inv := fun p ↦ Prod.ext (funext fun ℓ ↦ by simp [ℓ.2]) (by
            have hnot : ¬ ((⟨k - 1, by omega⟩ : Fin (M - 1)).1 + 1 < k) := by dsimp; omega
            simp [hnot]) }
      refine (Fintype.sum_equiv eK _ _ fun β ↦ ?_).symm
      let eP : {p : Fin M // p.1 < k + 1} ≃ Option {p : Fin M // p.1 < k} :=
        { toFun := fun p ↦ if hlt : p.1.1 < k then some ⟨p.1, hlt⟩ else none
          invFun := fun o ↦ match o with
            | some p => ⟨p.1, Nat.lt_succ_of_lt p.2⟩
            | none => ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩
          left_inv := fun p ↦ by
            by_cases hlt : p.1.1 < k
            · simp [hlt]
            · have hp : p = ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩ :=
                Subtype.ext (Fin.ext (by change p.1.1 = k; have := p.2; omega))
              rw [hp]; simp
          right_inv := fun o ↦ by cases o with | none => simp | some v => simp [v.2] }
      refine (Fintype.prod_equiv eP _ (fun o ↦ match o with
        | some p => θ p.1 (ttPrefixLeft r k (eK β).1 p, i p.1,
            ttPrefixRight r k (Nat.le_of_succ_le hk) ((finCongr hbk).symm (eK β).2) (eK β).1 p) ω
        | none => θ ⟨k, hk⟩ ((finCongr hbk).symm (eK β).2, i ⟨k, hk⟩, γ) ω) (fun p ↦ ?_)).trans ?_
      · by_cases hlt : p.1.1 < k
        · simp only [eP, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
          congr 1; refine Prod.ext (Fin.ext ?_) (Prod.ext rfl (Fin.ext ?_))
          · by_cases hp0 : p.1.1 = 0 <;> simp [ttPrefixLeft, hp0, eK]
          · have hne : p.1.1 ≠ k := by omega
            by_cases hpk : p.1.1 + 1 = k
            · have hidx : (⟨⟨p.1.1, by have := p.2; omega⟩, by dsimp; have := p.2; omega⟩ :
                  {ℓ : Fin (M - 1) // ℓ.1 + 1 < k + 1}) =
                  ⟨⟨k - 1, by omega⟩, by dsimp; omega⟩ :=
                Subtype.ext (Fin.ext (by change p.1.1 = k - 1; omega))
              simp only [ttPrefixRight, hpk, show k ≠ k + 1 from by omega, ↓reduceDIte,
                Fin.val_cast, finCongr_symm_apply, eK, Equiv.coe_fn_mk]
              exact congrArg (fun x ↦ (β x).1) hidx
            · simp [ttPrefixRight, hne, hpk, eK]
        · have hp_eq : p = ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩ :=
            Subtype.ext (Fin.ext (by change p.1.1 = k; have := p.2; omega))
          subst hp_eq
          have hnot : ¬ ((⟨k, hk⟩ : Fin M).1 < k) := by dsimp; omega
          simp only [eP, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
          congr 1; refine Prod.ext (Fin.ext ?_) (Prod.ext rfl (Fin.ext ?_))
          · simp [ttPrefixLeft, hk0, eK]
          · simp [ttPrefixRight]
      · rw [Fintype.prod_option, mul_comm]

/-- Equivalence between `TensorTrain.TTDecomposition.eval` and `rateOfFactors`
for the Tensor Train model. -/
theorem ttRate_eq_rateOfFactors {Ω : Type*} {M : ℕ} {N : Fin M → ℕ} {r : Fin (M - 1) → ℕ}
    (θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ) (i : TensorIndex N) (ω : Ω) :
    ttRate θ i ω = rateOfFactors θ (ttIdxMap r N) i ω := by
  let zL : Fin (ttBondProfile r ⟨M, Nat.lt_succ_self M⟩) :=
    ⟨0, by rw [show (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) = Fin.last M from rfl,
      ttBondProfile_last]; exact zero_lt_one⟩
  change (ttCores θ ω).eval i = _
  rw [TensorTrain.TTDecomposition.eval_def]
  change (ttCores θ ω).prefixMat M le_rfl i (ttFin0 r (Nat.zero_lt_succ M)) zL = _
  rw [ttCores_prefixMat_eq θ i ω M le_rfl zL, rateOfFactors_def]
  let eK : TTBondTuple r ≃ ((ℓ : {ℓ : Fin (M - 1) // ℓ.1 + 1 < M}) → Fin (r ℓ.1)) :=
    ⟨fun β ℓ ↦ β ℓ.1, fun β ℓ ↦ β ⟨ℓ, by have := ℓ.2; omega⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eP : Fin M ≃ {p : Fin M // p.1 < M} :=
    ⟨fun p ↦ ⟨p, p.2⟩, fun p ↦ p.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine Fintype.sum_equiv eK.symm _ _ fun β ↦ Fintype.prod_equiv eP.symm _ _ fun p ↦ rfl

/-- Prior assumption for the Tensor Train model. -/
abbrev IsTTPrior {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M : ℕ} (N : Fin M → ℕ) (r : Fin (M - 1) → ℕ)
    (θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ) (μ σSq : Fin M → ℝ) : Prop :=
  IsFactorPrior P (TTCoreIdx r N) θ μ σSq

theorem measurable_ttRate {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} {N : Fin M → ℕ}
    {r : Fin (M - 1) → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    (hθ : IsTTPrior P N r θ μ σSq) (i : TensorIndex N) : Measurable (ttRate θ i) := by
  rw [show ttRate θ i = rateOfFactors θ (ttIdxMap r N) i from
    funext (ttRate_eq_rateOfFactors θ i)]; exact measurable_rateOfFactors hθ (ttIdxMap r N) i

theorem memLp_ttRate {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} {N : Fin M → ℕ}
    {r : Fin (M - 1) → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    (hθ : IsTTPrior P N r θ μ σSq) (i : TensorIndex N) : MemLp (ttRate θ i) 2 P := by
  rw [show ttRate θ i = rateOfFactors θ (ttIdxMap r N) i from
    funext (ttRate_eq_rateOfFactors θ i)]; exact memLp_rateOfFactors hθ (ttIdxMap r N) i

end TTModel

/-! ### 2. General TT Monomial Formula (`prop:TT-monomial`, `eq:TT-vS-monomial`) -/

section TTMonomials

/-- Left physical mode adjacent to TT link `ℓ : Fin (M - 1)` (0-indexed `ℓ`). -/
def ttLeftMode {M : ℕ} (ℓ : Fin (M - 1)) : Fin M :=
  ⟨ℓ.1, by omega⟩

theorem ttLeftMode_def {M : ℕ} (ℓ : Fin (M - 1)) :
    ttLeftMode ℓ = ⟨ℓ.1, by omega⟩ := by rfl

/-- Right physical mode adjacent to TT link `ℓ : Fin (M - 1)` (0-indexed `ℓ + 1`). -/
def ttRightMode {M : ℕ} (ℓ : Fin (M - 1)) : Fin M :=
  ⟨ℓ.1 + 1, by omega⟩

theorem ttRightMode_def {M : ℕ} (ℓ : Fin (M - 1)) :
    ttRightMode ℓ = ⟨ℓ.1 + 1, by omega⟩ := by rfl

/-- Rank exponent `α_ℓ(S) = 2 - 1{ℓ ∈ S ∨ ℓ + 1 ∈ S}` for TT link `ℓ` and pattern `S`. -/
def ttAlpha {M : ℕ} (S : Finset (Fin M)) (ℓ : Fin (M - 1)) : ℕ :=
  if ttLeftMode ℓ ∈ S ∨ ttRightMode ℓ ∈ S then 1 else 2

theorem ttAlpha_def {M : ℕ} (S : Finset (Fin M)) (ℓ : Fin (M - 1)) :
    ttAlpha S ℓ = if ttLeftMode ℓ ∈ S ∨ ttRightMode ℓ ∈ S then 1 else 2 := by rfl

@[simp, grind =]
theorem ttAlpha_empty {M : ℕ} (ℓ : Fin (M - 1)) : ttAlpha (∅ : Finset (Fin M)) ℓ = 2 := by
  simp [ttAlpha_def]

/-- TT pure-interaction monomial `v_S` from Proposition `prop:TT-monomial` (`eq:TT-vS-monomial`):
`(∏ ℓ, r_ℓ^{α_ℓ(S)}) * (∏ p ∈ S, σ_p^2) * (∏ p ∉ S, μ_p^2)`. -/
def ttMonomial {M : ℕ} (r : Fin (M - 1) → ℕ) (μ σSq : Fin M → ℝ)
    (S : Finset (Fin M)) : ℝ :=
  (∏ ℓ : Fin (M - 1), (r ℓ : ℝ) ^ (ttAlpha S ℓ)) *
    (∏ p ∈ S, σSq p) * (∏ p ∈ Finset.univ \ S, μ p ^ 2)

theorem ttMonomial_def {M : ℕ} (r : Fin (M - 1) → ℕ) (μ σSq : Fin M → ℝ)
    (S : Finset (Fin M)) :
    ttMonomial r μ σSq S =
      (∏ ℓ : Fin (M - 1), (r ℓ : ℝ) ^ (ttAlpha S ℓ)) *
        (∏ p ∈ S, σSq p) * (∏ p ∈ Finset.univ \ S, μ p ^ 2) := by rfl

theorem ttMonomial_empty {M : ℕ} (r : Fin (M - 1) → ℕ) (μ σSq : Fin M → ℝ) :
    ttMonomial r μ σSq ∅ =
      (∏ ℓ : Fin (M - 1), (r ℓ : ℝ) ^ 2) * (∏ p : Fin M, μ p ^ 2) := by
  simp [ttMonomial_def]

theorem ttMonomial_ne_zero {M : ℕ} {r : Fin (M - 1) → ℕ} {μ σSq : Fin M → ℝ}
    {S : Finset (Fin M)} (hr : ∀ ℓ, 0 < r ℓ) (hμ : ∀ p, μ p ≠ 0)
    (hσ : ∀ p ∈ S, σSq p ≠ 0) : ttMonomial r μ σSq S ≠ 0 := by
  rw [ttMonomial_def]
  exact mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hr ℓ))))
    (Finset.prod_ne_zero_iff.mpr fun p hp ↦ hσ p hp))
    (Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero 2 (hμ p))

/-- Marginal mean of the TT rate tensor: `E[η_i] = (∏ ℓ, r_ℓ) * (∏ p, μ_p)`. -/
theorem tt_rateMean {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} {N : Fin M → ℕ}
    {r : Fin (M - 1) → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    (hθ : IsTTPrior P N r θ μ σSq) (i : TensorIndex N) :
    ∫ ω, ttRate θ i ω ∂P = (∏ ℓ : Fin (M - 1), (r ℓ : ℝ)) * (∏ p : Fin M, μ p) := by
  rw [show (fun ω ↦ ttRate θ i ω) = fun ω ↦ rateOfFactors θ (ttIdxMap r N) i ω from
      funext (ttRate_eq_rateOfFactors θ i),
    general_rateMean hθ (ttIdxMap r N) i, Fintype.card_pi, Nat.cast_prod]
  simp

/-- Squared marginal observation mean for the TT observation model. -/
theorem tt_obsMean_sq {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {M : ℕ} {N : Fin M → ℕ} {r : Fin (M - 1) → ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (hθ : IsTTPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (ttRate θ) Y φ)
    (i : TensorIndex N) :
    (∫ ω, Y i ω ∂P) ^ 2 = ttMonomial r μ σSq ∅ := by
  rw [hobs.obsMean_eq_rateMean i, tt_rateMean hθ i, mul_pow, ← Finset.prod_pow,
    ← Finset.prod_pow, ttMonomial_empty]

private lemma tt_count_eq_zero_of_not_subset {M : ℕ} {r : Fin (M - 1) → ℕ} {N : Fin M → ℕ}
    {T : Finset (Fin M)} {i j : TensorIndex N} (hT : ¬ T ⊆ sharedModes i j) :
    (∑ β : TTBondTuple r, ∑ β' : TTBondTuple r,
      if ∀ p ∈ T, ttIdxMap r N p i β = ttIdxMap r N p j β' then (1 : ℝ) else 0) = 0 := by
  rw [Finset.not_subset] at hT
  rcases hT with ⟨p, hpT, hpS⟩
  have hij : i p ≠ j p := by simpa [mem_sharedModes_iff] using hpS
  refine Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun β' _ ↦ ?_
  have hne : ¬ ∀ q ∈ T, ttIdxMap r N q i β = ttIdxMap r N q j β' := fun h ↦
    hij ((ttIdxMap_eq_iff.mp (h p hpT)).1)
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]

private lemma tt_count_eq_prod_alpha_of_subset {M : ℕ} {r : Fin (M - 1) → ℕ} {N : Fin M → ℕ}
    {T : Finset (Fin M)} {i j : TensorIndex N} (hT : T ⊆ sharedModes i j) :
    (∑ β : TTBondTuple r, ∑ β' : TTBondTuple r,
      if ∀ p ∈ T, ttIdxMap r N p i β = ttIdxMap r N p j β' then (1 : ℝ) else 0) =
      ∏ ℓ : Fin (M - 1), (r ℓ : ℝ) ^ (ttAlpha T ℓ) := by
  have hiff : ∀ β β' : TTBondTuple r,
      (∀ p ∈ T, ttIdxMap r N p i β = ttIdxMap r N p j β') ↔
        (∀ ℓ : Fin (M - 1), (ttLeftMode ℓ ∈ T ∨ ttRightMode ℓ ∈ T) → β ℓ = β' ℓ) := by
    intro β β'
    refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
    · rcases hp with hL | hR
      · let q : Fin (M - 1) := ⟨(ttLeftMode p).1, by simp only [ttLeftMode_def]; exact p.2⟩
        have hq : q = p := Fin.ext rfl
        exact hq ▸ (ttIdxMap_eq_iff.mp (h (ttLeftMode p) hL)).2.2
          (by simp only [ttLeftMode_def]; have := p.2; omega)
      · let q : Fin (M - 1) := ⟨(ttRightMode p).1 - 1, by simp only [ttRightMode_def]; omega⟩
        have hq : q = p := Fin.ext (by simp [q, ttRightMode_def])
        exact hq ▸ (ttIdxMap_eq_iff.mp (h (ttRightMode p) hR)).2.1 (by simp [ttRightMode_def])
    · rw [ttIdxMap_eq_iff]
      refine ⟨(mem_sharedModes_iff i j p).mp (hT hp), fun hp0 ↦ ?_, fun hpM ↦ ?_⟩
      · exact h ⟨p.1 - 1, by omega⟩ (Or.inr (by
          rwa [show ttRightMode ⟨p.1 - 1, by omega⟩ = p from
            Fin.ext (by simp [ttRightMode_def]; omega)]))
      · exact h ⟨p.1, by omega⟩ (Or.inl (by
          rwa [show ttLeftMode ⟨p.1, by omega⟩ = p from Fin.ext rfl]))
  let e : (TTBondTuple r × TTBondTuple r) ≃ ((ℓ : Fin (M - 1)) → (Fin (r ℓ) × Fin (r ℓ))) :=
    { toFun := fun p ℓ ↦ (p.1 ℓ, p.2 ℓ),
      invFun := fun p ↦ (fun ℓ ↦ (p ℓ).1, fun ℓ ↦ (p ℓ).2),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hsum : (∑ β : TTBondTuple r, ∑ β' : TTBondTuple r,
      if ∀ p ∈ T, ttIdxMap r N p i β = ttIdxMap r N p j β' then (1 : ℝ) else 0) =
      ∑ p : (ℓ : Fin (M - 1)) → (Fin (r ℓ) × Fin (r ℓ)),
        ∏ ℓ : Fin (M - 1),
          (if (ttLeftMode ℓ ∈ T ∨ ttRightMode ℓ ∈ T) → (p ℓ).1 = (p ℓ).2
           then (1 : ℝ) else 0) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun p ↦ ?_
    rw [if_congr (hiff p.1 p.2) rfl rfl]
    by_cases hcond : ∀ ℓ : Fin (M - 1), (ttLeftMode ℓ ∈ T ∨ ttRightMode ℓ ∈ T) → p.1 ℓ = p.2 ℓ
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond)]
      exact (Finset.prod_eq_one fun ℓ _ ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (hcond ℓ))).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h)]
      push Not at hcond
      rcases hcond with ⟨ℓ, hℓ1, hℓ2⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ ℓ)
        (ite_eq_right_iff.mpr fun h ↦ False.elim (hℓ2 (h hℓ1)))).symm
  rw [hsum, ← Fintype.prod_sum fun ℓ (x : Fin (r ℓ) × Fin (r ℓ)) ↦
      if (ttLeftMode ℓ ∈ T ∨ ttRightMode ℓ ∈ T) → x.1 = x.2 then (1 : ℝ) else 0]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [Fintype.sum_prod_type, ttAlpha_def]
  by_cases hℓ : ttLeftMode ℓ ∈ T ∨ ttRightMode ℓ ∈ T <;> simp [hℓ, sq]

/-- Rate covariance decomposition for the TT model:
`Cov(η_i, η_j) = ∑_{∅ ≠ T ⊆ sharedModes i j} ttMonomial r μ σSq T`. -/
theorem tt_rateCov {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} {N : Fin M → ℕ}
    {r : Fin (M - 1) → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    (hθ : IsTTPrior P N r θ μ σSq) (i j : TensorIndex N) :
    cov[ttRate θ i, ttRate θ j; P] =
      ∑ T ∈ (sharedModes i j).powerset.filter Finset.Nonempty, ttMonomial r μ σSq T := by
  rw [show ttRate θ i = rateOfFactors θ (ttIdxMap r N) i from
      funext (ttRate_eq_rateOfFactors θ i),
    show ttRate θ j = rateOfFactors θ (ttIdxMap r N) j from
      funext (ttRate_eq_rateOfFactors θ j),
    general_rateCov_eq_sum_nonempty hθ (ttIdxMap r N) i j]
  trans ∑ T ∈ (Finset.univ : Finset (Fin M)).powerset.filter Finset.Nonempty,
      if T ⊆ sharedModes i j then ttMonomial r μ σSq T else 0
  · refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hcnt : (∑ β : TTBondTuple r, ∑ β' : TTBondTuple r,
        if ∀ p ∈ T, ttIdxMap r N p i β = ttIdxMap r N p j β' then (1 : ℝ) else 0) =
        if T ⊆ sharedModes i j then ∏ ℓ : Fin (M - 1), (r ℓ : ℝ) ^ ttAlpha T ℓ else 0 := by
      by_cases hT : T ⊆ sharedModes i j
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hT)]
        convert tt_count_eq_prod_alpha_of_subset hT
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hT h)]
        convert tt_count_eq_zero_of_not_subset hT
    convert congrArg (· * (∏ p ∈ T, σSq p) * ∏ p ∈ Finset.univ \ T, μ p ^ 2) hcnt
    by_cases hT : T ⊆ sharedModes i j
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hT),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hT), ttMonomial_def]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hT h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hT h), zero_mul, zero_mul]
  · rw [← Finset.sum_filter]; congr 1; ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]; tauto

private lemma pureTerm_congr {α : Type*} {C₁ C₂ : Finset α → ℝ} {S : Finset α}
    (h : ∀ T ⊆ S, C₁ T = C₂ T) : pureTerm C₁ S = pureTerm C₂ S := by
  rw [pureTerm_def, pureTerm_def]
  exact Finset.sum_congr rfl fun T hT ↦ by rw [h T (Finset.mem_powerset.mp hT)]

/-- General TT rate monomial formula (Proposition `prop:TT-monomial`, rate-tensor form). -/
theorem prop_TT_monomial_rate {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} {N : Fin M → ℕ}
    {r : Fin (M - 1) → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    (hθ : IsTTPrior P N r θ μ σSq) (hN : ∀ m, 2 ≤ N m)
    {S : Finset (Fin M)} (hS : S.Nonempty) (C_rate : Finset (Fin M) → ℝ)
    (hC : ∀ T ⊆ S, ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_rate T = cov[ttRate θ i, ttRate θ j; P]) :
    pureTerm C_rate S = ttMonomial r μ σSq S := by
  have hcongr : pureTerm C_rate S =
      pureTerm (fun T ↦ ∑ U ∈ T.powerset.filter Finset.Nonempty, ttMonomial r μ σSq U) S := by
    refine pureTerm_congr fun T hTS ↦ ?_
    obtain ⟨i, j, hij⟩ := exists_pair_sharedModes hN T
    rw [hC T hTS i j hij, tt_rateCov hθ i j, (isExactSharing_def T i j).mp hij]
  rw [hcongr]
  exact pureTerm_of_eq_sum_nonempty (fun _ ↦ rfl) hS

/-- General TT observable monomial formula (Proposition `prop:TT-monomial`, `eq:TT-vS-monomial`):
for any nonempty proper subset `S ⊂ Finset.univ`, `pureTerm C_obs S = ttMonomial r μ σSq S`. -/
theorem prop_TT_monomial_obs {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {M : ℕ} {N : Fin M → ℕ} {r : Fin (M - 1) → ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (hθ : IsTTPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (ttRate θ) Y φ)
    (hN : ∀ m, 2 ≤ N m) {S : Finset (Fin M)} (hS : S.Nonempty) (hSsub : S ⊂ Finset.univ)
    (C_obs : Finset (Fin M) → ℝ)
    (hC : ∀ T ⊆ S, ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_obs T = cov[Y i, Y j; P]) :
    pureTerm C_obs S = ttMonomial r μ σSq S :=
  prop_TT_monomial_rate hθ hN hS C_obs fun T hTS i j hij ↦ by
    rw [hC T hTS i j hij, hobs.obsCov_eq_rateCov
      (ne_of_sharedModes_ssubset (lt_of_le_of_lt hTS hSsub) ((isExactSharing_def T i j).mp hij))]

end TTMonomials

/-! ### 3. Public Ratio Algebra API for `ttMonomial` -/

section TTRatios

private lemma prod_sigma_mul_mu_eq {M : ℕ} (μ σSq : Fin M → ℝ) (S : Finset (Fin M)) :
    (∏ p ∈ S, σSq p) * (∏ p ∈ Finset.univ \ S, μ p ^ 2) =
      ∏ p : Fin M, if p ∈ S then σSq p else μ p ^ 2 := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p ↦ p ∈ S)
    (fun p ↦ if p ∈ S then σSq p else μ p ^ 2),
    show Finset.univ.filter (fun p : Fin M ↦ p ∈ S) = S from by ext p; simp,
    show Finset.univ.filter (fun p : Fin M ↦ ¬ p ∈ S) = Finset.univ \ S from by ext p; simp]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun p hp ↦ (ite_eq_left_iff.mpr fun h ↦ False.elim (h hp)).symm)
    (Finset.prod_congr rfl fun p hp ↦
      (ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_sdiff.mp hp).2 h)).symm)

theorem ttProd_ite_eq_rank {M : ℕ} (r : Fin (M - 1) → ℕ) (b : Fin (M - 1)) :
    (∏ ℓ : Fin (M - 1), (r ℓ : ℝ) ^ (if ℓ = b then 1 else 0)) = (r b : ℝ) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
  have hrest : (∏ ℓ ∈ Finset.univ.erase b, (r ℓ : ℝ) ^ (if ℓ = b then 1 else 0)) = 1 :=
    Finset.prod_eq_one fun ℓ hℓ ↦ by simp [(Finset.mem_erase.mp hℓ).1]
  rw [hrest, mul_one]; simp

private lemma ttMonomial_mul_eq_mul_of_exponents {M : ℕ} (r : Fin (M - 1) → ℕ)
    (μ σSq : Fin M → ℝ) {A B C D : Finset (Fin M)} {eNum eDen : Fin (M - 1) → ℕ}
    (hα : ∀ ℓ : Fin (M - 1),
      ttAlpha A ℓ + ttAlpha B ℓ + eNum ℓ = ttAlpha C ℓ + ttAlpha D ℓ + eDen ℓ)
    (hm : ∀ p : Fin M,
      (if p ∈ A then (1 : ℕ) else 0) + (if p ∈ B then 1 else 0) =
        (if p ∈ C then 1 else 0) + (if p ∈ D then 1 else 0)) :
    ttMonomial r μ σSq A * ttMonomial r μ σSq B * (∏ ℓ, (r ℓ : ℝ) ^ eNum ℓ) =
      ttMonomial r μ σSq C * ttMonomial r μ σSq D * (∏ ℓ, (r ℓ : ℝ) ^ eDen ℓ) := by
  simp only [ttMonomial_def, mul_assoc, prod_sigma_mul_mu_eq]
  have hrank : (∏ ℓ, (r ℓ : ℝ) ^ ttAlpha A ℓ) * (∏ ℓ, (r ℓ : ℝ) ^ ttAlpha B ℓ) *
      (∏ ℓ, (r ℓ : ℝ) ^ eNum ℓ) = (∏ ℓ, (r ℓ : ℝ) ^ ttAlpha C ℓ) *
      (∏ ℓ, (r ℓ : ℝ) ^ ttAlpha D ℓ) * (∏ ℓ, (r ℓ : ℝ) ^ eDen ℓ) := by
    simp_rw [← Finset.prod_mul_distrib, ← pow_add]
    exact Finset.prod_congr rfl fun ℓ _ ↦ by rw [hα ℓ]
  have hmom : (∏ p : Fin M, if p ∈ A then σSq p else μ p ^ 2) *
      (∏ p : Fin M, if p ∈ B then σSq p else μ p ^ 2) =
      (∏ p : Fin M, if p ∈ C then σSq p else μ p ^ 2) *
      (∏ p : Fin M, if p ∈ D then σSq p else μ p ^ 2) := by
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hmp := hm p
    by_cases hA : p ∈ A <;> by_cases hB : p ∈ B <;>
      by_cases hC : p ∈ C <;> by_cases hD : p ∈ D <;>
      simp [hA, hB, hC, hD] at hmp ⊢ <;> ring
  linear_combination (∏ p : Fin M, if p ∈ A then σSq p else μ p ^ 2) *
      (∏ p : Fin M, if p ∈ B then σSq p else μ p ^ 2) * hrank +
    (∏ ℓ, (r ℓ : ℝ) ^ ttAlpha C ℓ) * (∏ ℓ, (r ℓ : ℝ) ^ ttAlpha D ℓ) *
      (∏ ℓ, (r ℓ : ℝ) ^ eDen ℓ) * hmom

theorem ttMonomial_div_eq_of_insert {M : ℕ} {r : Fin (M - 1) → ℕ} {μ σSq : Fin M → ℝ}
    {m : Fin M} {B : Finset (Fin M)} (hm : m ∉ B) {eNum eDen : Fin (M - 1) → ℕ}
    (hα : ∀ ℓ : Fin (M - 1), ttAlpha (insert m B) ℓ + eNum ℓ = ttAlpha B ℓ + eDen ℓ)
    (hr : ∀ ℓ, 0 < r ℓ) (hμ : ∀ p, μ p ≠ 0) (hσ : ∀ p ∈ B, σSq p ≠ 0) :
    ttMonomial r μ σSq (insert m B) / ttMonomial r μ σSq B =
      ((∏ ℓ, (r ℓ : ℝ) ^ eDen ℓ) / (∏ ℓ, (r ℓ : ℝ) ^ eNum ℓ)) * (σSq m / μ m ^ 2) := by
  have hBne := ttMonomial_ne_zero hr hμ hσ
  have heNum_ne : (∏ ℓ : Fin (M - 1), (r ℓ : ℝ) ^ eNum ℓ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (hr ℓ).ne')
  have hμm := hμ m
  have hrank : (∏ ℓ, (r ℓ : ℝ) ^ ttAlpha (insert m B) ℓ) * (∏ ℓ, (r ℓ : ℝ) ^ eNum ℓ) =
      (∏ ℓ, (r ℓ : ℝ) ^ ttAlpha B ℓ) * (∏ ℓ, (r ℓ : ℝ) ^ eDen ℓ) := by
    simp_rw [← Finset.prod_mul_distrib, ← pow_add]
    exact Finset.prod_congr rfl fun ℓ _ ↦ by rw [hα ℓ]
  have hmom : (∏ p ∈ insert m B, σSq p) * (∏ p ∈ Finset.univ \ insert m B, μ p ^ 2) * μ m ^ 2 =
      (∏ p ∈ B, σSq p) * (∏ p ∈ Finset.univ \ B, μ p ^ 2) * σSq m := by
    have hsdiff : Finset.univ \ B = insert m (Finset.univ \ insert m B) := by
      ext p; by_cases hp : p = m <;> simp [hp, hm]
    rw [Finset.prod_insert hm, hsdiff, Finset.prod_insert (by simp)]; ring
  have hpoly : ttMonomial r μ σSq (insert m B) * (∏ ℓ, (r ℓ : ℝ) ^ eNum ℓ) * μ m ^ 2 =
      ttMonomial r μ σSq B * (∏ ℓ, (r ℓ : ℝ) ^ eDen ℓ) * σSq m := by
    simp only [ttMonomial_def]
    linear_combination
      ((∏ p ∈ insert m B, σSq p) * (∏ p ∈ Finset.univ \ insert m B, μ p ^ 2) * μ m ^ 2) * hrank +
      ((∏ ℓ, (r ℓ : ℝ) ^ ttAlpha B ℓ) * (∏ ℓ, (r ℓ : ℝ) ^ eDen ℓ)) * hmom
  field_simp [hBne, heNum_ne, hμm]; linarith

theorem ttMonomial_ratio_eq_rank {M : ℕ} {r : Fin (M - 1) → ℕ} {μ σSq : Fin M → ℝ}
    {A B C D : Finset (Fin M)} (b : Fin (M - 1))
    (hα : ∀ ℓ : Fin (M - 1),
      ttAlpha A ℓ + ttAlpha B ℓ = ttAlpha C ℓ + ttAlpha D ℓ + if ℓ = b then 1 else 0)
    (hm : ∀ p : Fin M,
      (if p ∈ A then (1 : ℕ) else 0) + (if p ∈ B then 1 else 0) =
        (if p ∈ C then 1 else 0) + (if p ∈ D then 1 else 0))
    (hr : ∀ ℓ, 0 < r ℓ) (hμ : ∀ p, μ p ≠ 0)
    (hσC : ∀ p ∈ C, σSq p ≠ 0) (hσD : ∀ p ∈ D, σSq p ≠ 0) :
    (ttMonomial r μ σSq A * ttMonomial r μ σSq B) /
        (ttMonomial r μ σSq C * ttMonomial r μ σSq D) = (r b : ℝ) := by
  have hpoly := ttMonomial_mul_eq_mul_of_exponents r μ σSq (A := A) (B := B) (C := C) (D := D)
    (eNum := fun _ ↦ 0) (eDen := fun ℓ ↦ if ℓ = b then 1 else 0)
    (fun ℓ ↦ by simpa using hα ℓ) hm
  rw [Finset.prod_eq_one (fun _ _ ↦ pow_zero _), mul_one, ttProd_ite_eq_rank] at hpoly
  rw [div_eq_iff (mul_ne_zero (ttMonomial_ne_zero hr hμ hσC) (ttMonomial_ne_zero hr hμ hσD))]
  linarith

theorem ttMonomial_ratio_eq_rank_div {M : ℕ} {r : Fin (M - 1) → ℕ} {μ σSq : Fin M → ℝ}
    {A B C D : Finset (Fin M)} (b₀ b₁ : Fin (M - 1))
    (hα : ∀ ℓ : Fin (M - 1),
      ttAlpha A ℓ + ttAlpha B ℓ + (if ℓ = b₀ then 1 else 0) =
        ttAlpha C ℓ + ttAlpha D ℓ + (if ℓ = b₁ then 1 else 0))
    (hm : ∀ p : Fin M,
      (if p ∈ A then (1 : ℕ) else 0) + (if p ∈ B then 1 else 0) =
        (if p ∈ C then 1 else 0) + (if p ∈ D then 1 else 0))
    (hr : ∀ ℓ, 0 < r ℓ) (hμ : ∀ p, μ p ≠ 0)
    (hσC : ∀ p ∈ C, σSq p ≠ 0) (hσD : ∀ p ∈ D, σSq p ≠ 0) :
    (ttMonomial r μ σSq A * ttMonomial r μ σSq B) /
        (ttMonomial r μ σSq C * ttMonomial r μ σSq D) = (r b₁ : ℝ) / (r b₀ : ℝ) := by
  have hCne := ttMonomial_ne_zero hr hμ hσC
  have hDne := ttMonomial_ne_zero hr hμ hσD
  have hr0 : (r b₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hr b₀).ne'
  have hpoly := ttMonomial_mul_eq_mul_of_exponents r μ σSq (A := A) (B := B) (C := C) (D := D)
    (eNum := fun ℓ ↦ if ℓ = b₀ then 1 else 0) (eDen := fun ℓ ↦ if ℓ = b₁ then 1 else 0) hα hm
  rw [ttProd_ite_eq_rank, ttProd_ite_eq_rank] at hpoly
  field_simp [hCne, hDne, hr0]; linarith

theorem ttObsPureTerm_eq_ttMonomial {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {M : ℕ} {N : Fin M → ℕ} {r : Fin (M - 1) → ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (hθ : IsTTPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (ttRate θ) Y φ)
    (hN : ∀ m, 2 ≤ N m) (C_obs : Finset (Fin M) → ℝ)
    (hC : ∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_obs T = cov[Y i, Y j; P])
    {S : Finset (Fin M)} (hS : S.Nonempty) (hScard : S.card < M) :
    pureTerm C_obs S = ttMonomial r μ σSq S :=
  prop_TT_monomial_obs hθ hobs hN hS
    (Finset.ssubset_univ_iff.mpr fun heq ↦ by
      have hc := congrArg Finset.card heq; rw [Finset.card_univ, Fintype.card_fin] at hc; omega)
    C_obs (fun T hTS i j hij ↦ hC T (lt_of_le_of_lt hTS (Finset.ssubset_univ_iff.mpr fun heq ↦ by
      have hc := congrArg Finset.card heq; rw [Finset.card_univ, Fintype.card_fin] at hc; omega))
      i j hij)

theorem tt_obsPureTerm_singleton {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {M : ℕ} {N : Fin M → ℕ} {r : Fin (M - 1) → ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (hθ : IsTTPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (ttRate θ) Y φ)
    (hM : 2 ≤ M) (hN : ∀ m, 2 ≤ N m) (C_obs : Finset (Fin M) → ℝ)
    (hC : ∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_obs T = cov[Y i, Y j; P]) (a : Fin M) :
    pureTerm C_obs {a} = ttMonomial r μ σSq {a} :=
  ttObsPureTerm_eq_ttMonomial hθ hobs hN C_obs hC ⟨a, by simp⟩
    (Finset.card_singleton a ▸ by omega)

theorem tt_obsPureTerm_pair {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {M : ℕ} {N : Fin M → ℕ} {r : Fin (M - 1) → ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (hθ : IsTTPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (ttRate θ) Y φ)
    (hM : 3 ≤ M) (hN : ∀ m, 2 ≤ N m) (C_obs : Finset (Fin M) → ℝ)
    (hC : ∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_obs T = cov[Y i, Y j; P]) (a b : Fin M) :
    pureTerm C_obs {a, b} = ttMonomial r μ σSq {a, b} :=
  ttObsPureTerm_eq_ttMonomial hθ hobs hN C_obs hC ⟨a, by simp⟩
    (lt_of_le_of_lt Finset.card_le_two hM)

theorem tt_obsPureTerm_triple {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {M : ℕ} {N : Fin M → ℕ} {r : Fin (M - 1) → ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (hθ : IsTTPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (ttRate θ) Y φ)
    (hM : 4 ≤ M) (hN : ∀ m, 2 ≤ N m) (C_obs : Finset (Fin M) → ℝ)
    (hC : ∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_obs T = cov[Y i, Y j; P]) (a b c : Fin M) :
    pureTerm C_obs {a, b, c} = ttMonomial r μ σSq {a, b, c} :=
  ttObsPureTerm_eq_ttMonomial hθ hobs hN C_obs hC ⟨a, by simp⟩
    (lt_of_le_of_lt Finset.card_le_three hM)

end TTRatios

end Papers.arxiv_2510_14523
