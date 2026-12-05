module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Sajal Mukherjee, Kuldeep
   Saha, "Corrigendum to "Topology of matching complexes of complete graphs via discrete Morse
   theory'' [arXiv:2305.02973, Discrete Math. Theor. Comput. Sci. 26:3#13 (2024)]",
   arXiv:2505.01477 (v1), https://arxiv.org/abs/2505.01477. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteMorseCancellation
public import PaperLib.AlgebraicTopology.SimplicialComplex.MatchingComplex
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Base Gradient Vector Field $\mathcal{M}^*$ on the Matching Complex $M_7$

This module constructs the matching complex $M_7$ of the complete graph $K_7$ on the $7$ grid
vertices $v_{11}, v_{12}, v_{13}, v_{21}, v_{22}, v_{23}, v_{31}$ used in the figures of
`arXiv:2505.01477v1`, develops element-order matching cascades on abstract simplicial complexes
with an unconditional acyclicity proof, defines the discrete vector fields $\mathcal{M}$ and
$\mathcal{M}^*$, and proves that both $\mathcal{M}$ and $\mathcal{M}^*$ are gradient vector
fields on $M_7$.

## Main declarations

- `v11`, `v12`, `v13`, `v21`, `v22`, `v23`, `v31`, `K7`, `M7`, `mkEdge`, `isMatching7`,
  `isMatching7_eq_true_iff`: canonical graph and matching complex on `Fin 7`.
- `eta1`, `eta2`, `eta3`, `sigma1`, `sigma2`, `sigma3`, `sigma4`, `e12_13`: named simplices from
  Sections 1 and 2 of `arXiv:2505.01477v1`.
- `cascadeStepU`, `cascadeUpFrom`, `cascadeDownFrom`, `cascadeRemAt`, `cascadeStageUp`,
  `cascadeDV`, `cascadeDV_up`, `cascadeDV_down`, `cascadeDV_isGradientVectorField`: general
  element-order matching cascade and its acyclicity proof under standard Lean axioms.
- `mSeq`, `mStarSeq`, `mField`, `mStar`, `mStar_up_apply`, `mStar_down_apply`,
  `isCritical_mStar_iff_remAt`, `mField_isGradientVectorField`, `mStar_isGradientVectorField`:
  construction, criticality characterization, and acyclicity of $\mathcal{M}$ and $\mathcal{M}^*$.

## Source correspondence

- `matching-complex-corrigendum.tex` (`arXiv:2505.01477v1`):
  - Section 1 (L53–L58): `M7`, `mField`, `mStar`, `eta3`, `sigma1`, `sigma2`, `sigma3`, `sigma4`.
  - Section 2 (L597–L664): `eta1`, `eta2`, `eta3`.
-/

namespace Papers.arxiv_2505_01477

open Finset AbstractSimplicialComplex SimpleGraph

/-! ### 1. Element-order matching cascades on abstract simplicial complexes -/

section ElementCascade

@[expose] public section

/-- Single element-matching survivor predicate for vertex `e` on `U`: removes every matched pair
`(α, insert e α)` with `e ∉ α`, `α ∈ U`, and `insert e α ∈ U`. -/
def cascadeStepU {ι : Type*} [DecidableEq ι] (e : ι) (U : Finset ι → Bool) (σ : Finset ι) :
    Bool :=
  if U σ then if e ∈ σ then !U (σ.erase e) else !U (insert e σ) else false

/-- Upward partner map induced by an element-matching cascade along `es` from initial set `U`. -/
def cascadeUpFrom {ι : Type*} [DecidableEq ι] (U : Finset ι → Bool) :
    List ι → Finset ι → Option (Finset ι)
  | [], _ => none
  | e :: es, σ =>
    if U σ && !(e ∈ σ) && U (insert e σ) then some (insert e σ)
    else cascadeUpFrom (cascadeStepU e U) es σ

/-- Downward partner map induced by an element-matching cascade along `es` from initial set `U`. -/
def cascadeDownFrom {ι : Type*} [DecidableEq ι] (U : Finset ι → Bool) :
    List ι → Finset ι → Option (Finset ι)
  | [], _ => none
  | e :: es, σ =>
    if U σ && (e ∈ σ) && U (σ.erase e) then some (σ.erase e)
    else cascadeDownFrom (cascadeStepU e U) es σ

/-- Survivor predicate after running `k` steps of `es` starting from `U`. -/
def cascadeRemAt {ι : Type*} [DecidableEq ι] (U : Finset ι → Bool) (es : List ι) :
    ℕ → Finset ι → Bool
  | 0, σ => U σ
  | k + 1, σ =>
    match es[k]? with
    | none => cascadeRemAt U es k σ
    | some e => cascadeStepU e (cascadeRemAt U es k) σ

/-- Stage index at which `σ` is matched upward in `cascadeUpFrom U es σ`, or `es.length` if it is
not matched upward. -/
def cascadeStageUp {ι : Type*} [DecidableEq ι] (U : Finset ι → Bool) :
    List ι → Finset ι → ℕ
  | [], _ => 0
  | e :: es, σ =>
    if U σ && !(e ∈ σ) && U (insert e σ) then 0
    else cascadeStageUp (cascadeStepU e U) es σ + 1

end

public section

/-- Definitional unfolding of `cascadeStepU`. -/
theorem cascadeStepU_def {ι : Type*} [DecidableEq ι] (e : ι) (U : Finset ι → Bool)
    (σ : Finset ι) :
    cascadeStepU e U σ =
      (if U σ then if e ∈ σ then !U (σ.erase e) else !U (insert e σ) else false) :=
  rfl

/-- Zero-step evaluation of `cascadeRemAt`. -/
@[simp]
theorem cascadeRemAt_zero {ι : Type*} [DecidableEq ι] (U : Finset ι → Bool) (es : List ι)
    (σ : Finset ι) : cascadeRemAt U es 0 σ = U σ :=
  rfl

/-- Recursive step equation for `cascadeRemAt`. -/
theorem cascadeRemAt_succ {ι : Type*} [DecidableEq ι] (U : Finset ι → Bool) (es : List ι)
    (k : ℕ) (σ : Finset ι) :
    cascadeRemAt U es (k + 1) σ =
      match es[k]? with
      | none => cascadeRemAt U es k σ
      | some e => cascadeStepU e (cascadeRemAt U es k) σ :=
  rfl

private lemma cascadeStepU_imp {ι : Type*} [DecidableEq ι] {e : ι} {U : Finset ι → Bool}
    {σ : Finset ι} (h : cascadeStepU e U σ = true) : U σ = true := by
  dsimp only [cascadeStepU] at h
  split_ifs at h with h1
  · exact h1
  · exact h1

private lemma cascadeUpFrom_eq_none_of_false {ι : Type*} [DecidableEq ι] {U : Finset ι → Bool}
    {es : List ι} {σ : Finset ι} (h : U σ = false) :
    cascadeUpFrom U es σ = none := by
  induction es generalizing U with
  | nil => rfl
  | cons e es ih =>
    dsimp only [cascadeUpFrom]
    rw [h]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ih (by dsimp only [cascadeStepU]; rw [h]; rfl)

private lemma cascadeDownFrom_eq_none_of_false {ι : Type*} [DecidableEq ι] {U : Finset ι → Bool}
    {es : List ι} {σ : Finset ι} (h : U σ = false) :
    cascadeDownFrom U es σ = none := by
  induction es generalizing U with
  | nil => rfl
  | cons e es ih =>
    dsimp only [cascadeDownFrom]
    rw [h]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ih (by dsimp only [cascadeStepU]; rw [h]; rfl)

private lemma cascadeUpFrom_mem {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {U : Finset ι → Bool} (hU : ∀ σ, U σ = true → σ ∈ K)
    {es : List ι} {α β : Finset ι} (h : cascadeUpFrom U es α = some β) :
    α ∈ K ∧ β ∈ K ∧ IsCodimOneFace α β := by
  induction es generalizing U with
  | nil => simp [cascadeUpFrom] at h
  | cons e es ih =>
    dsimp only [cascadeUpFrom] at h
    split_ifs at h with hc
    · cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      exact ⟨hU _ hc.1.1, hU _ hc.2, isCodimOneFace_insert hc.1.2⟩
    · exact ih (fun σ hσ ↦ hU σ (cascadeStepU_imp hσ)) h

private lemma cascadeUpFrom_iff_downFrom {ι : Type*} [DecidableEq ι] {U : Finset ι → Bool}
    {es : List ι} {α β : Finset ι} :
    cascadeUpFrom U es α = some β ↔ cascadeDownFrom U es β = some α := by
  induction es generalizing U with
  | nil => simp [cascadeUpFrom, cascadeDownFrom]
  | cons e es ih =>
    dsimp only [cascadeUpFrom, cascadeDownFrom]
    by_cases hup : (U α && !(e ∈ α) && U (insert e α)) = true
    · have hc := hup
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      simp only [hup, ↓reduceIte]
      constructor
      · intro h; cases h
        have hdn : (U (insert e α) && (e ∈ insert e α) && U α) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, mem_insert_self]
          exact ⟨⟨hc.2, trivial⟩, hc.1.1⟩
        simp only [erase_insert hc.1.2, hdn, ↓reduceIte]
      · intro h; split_ifs at h with hdn
        · cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hdn
          rw [insert_erase hdn.1.2]
        · exfalso
          have h0 : cascadeStepU e U α = false := by
            simp [cascadeStepU, hc.1.1, hc.1.2, hc.2]
          have hup' := (ih (U := cascadeStepU e U)).mpr h
          rw [cascadeUpFrom_eq_none_of_false h0] at hup'
          cases hup'
    · have hupF : (U α && !(e ∈ α) && U (insert e α)) = false :=
        Bool.eq_false_iff.mpr hup
      simp only [hupF, Bool.false_eq_true, ↓reduceIte]
      by_cases hdn : (U β && (e ∈ β) && U (β.erase e)) = true
      · have hc := hdn
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [hdn, ↓reduceIte]
        constructor
        · intro h
          have h0 : cascadeStepU e U β = false := by
            simp [cascadeStepU, hc.1.1, hc.1.2, hc.2]
          have hdn' := (ih (U := cascadeStepU e U)).mp h
          rw [cascadeDownFrom_eq_none_of_false h0] at hdn'
          cases hdn'
        · intro h; cases h
          exfalso; apply hup
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          exact ⟨⟨hc.2, notMem_erase e β⟩, by rw [insert_erase hc.1.2]; exact hc.1.1⟩
      · have hdnF : (U β && (e ∈ β) && U (β.erase e)) = false :=
          Bool.eq_false_iff.mpr hdn
        simp only [hdnF, Bool.false_eq_true, ↓reduceIte]
        exact ih

private lemma cascadeUp_none_of_down_some {ι : Type*} [DecidableEq ι] {U : Finset ι → Bool}
    {es : List ι} {σ α : Finset ι} (h : cascadeDownFrom U es σ = some α) :
    cascadeUpFrom U es σ = none := by
  induction es generalizing U with
  | nil => simp [cascadeDownFrom] at h
  | cons e es ih =>
    dsimp only [cascadeDownFrom] at h
    dsimp only [cascadeUpFrom]
    split_ifs at h with hdn
    · have hc := hdn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hup : (U σ && !(e ∈ σ) && U (insert e σ)) = false := by simp [hc.1.2]
      simp only [hup, Bool.false_eq_true, ↓reduceIte]
      exact cascadeUpFrom_eq_none_of_false (by simp [cascadeStepU, hc.1.1, hc.1.2, hc.2])
    · split_ifs with hup
      · have hc := hup
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
        have h0 : cascadeStepU e U σ = false := by
          simp [cascadeStepU, hc.1.1, hc.1.2, hc.2]
        rw [cascadeDownFrom_eq_none_of_false h0] at h; cases h
      · exact ih h

/-- Discrete vector field on `K` formed by sequential element-order matching along `es`. -/
def cascadeDV {ι : Type*} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (base : Finset ι → Bool) (hbase : ∀ σ, base σ = true → σ ∈ K)
    (hmem : ∀ σ, σ ∉ K → base σ = false) (es : List ι) : DiscreteVectorField K where
  up := cascadeUpFrom base es
  down := cascadeDownFrom base es
  up_mem h := cascadeUpFrom_mem hbase h
  up_iff_down := cascadeUpFrom_iff_downFrom
  up_none_of_down_some h := cascadeUp_none_of_down_some h
  up_eq_none_of_notMem hσ := cascadeUpFrom_eq_none_of_false (hmem _ hσ)
  down_eq_none_of_notMem hσ := cascadeDownFrom_eq_none_of_false (hmem _ hσ)

/-- Evaluation lemma for `(cascadeDV K base hbase hmem es).up`. -/
@[simp]
theorem cascadeDV_up {ι : Type*} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (base : Finset ι → Bool) (hbase : ∀ σ, base σ = true → σ ∈ K)
    (hmem : ∀ σ, σ ∉ K → base σ = false) (es : List ι) (σ : Finset ι) :
    (cascadeDV K base hbase hmem es).up σ = cascadeUpFrom base es σ := by
  rfl

/-- Evaluation lemma for `(cascadeDV K base hbase hmem es).down`. -/
@[simp]
theorem cascadeDV_down {ι : Type*} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (base : Finset ι → Bool) (hbase : ∀ σ, base σ = true → σ ∈ K)
    (hmem : ∀ σ, σ ∉ K → base σ = false) (es : List ι) (σ : Finset ι) :
    (cascadeDV K base hbase hmem es).down σ = cascadeDownFrom base es σ := by
  rfl

private lemma cascadeRemAt_cons_succ {ι : Type*} [DecidableEq ι] (U : Finset ι → Bool)
    (e : ι) (es : List ι) (k : ℕ) (σ : Finset ι) :
    cascadeRemAt U (e :: es) (k + 1) σ = cascadeRemAt (cascadeStepU e U) es k σ := by
  induction k generalizing σ with
  | zero => rfl
  | succ m ih =>
    change (match es[m]? with
      | none => cascadeRemAt U (e :: es) (m + 1) σ
      | some e' => cascadeStepU e' (cascadeRemAt U (e :: es) (m + 1)) σ) =
      match es[m]? with
      | none => cascadeRemAt (cascadeStepU e U) es m σ
      | some e' => cascadeStepU e' (cascadeRemAt (cascadeStepU e U) es m) σ
    cases es[m]? <;> simp [cascadeStepU, ih]

private lemma cascadeRemAt_antitone {ι : Type*} [DecidableEq ι] (U : Finset ι → Bool)
    (es : List ι) {m n : ℕ} (hmn : m ≤ n) {σ : Finset ι}
    (hn : cascadeRemAt U es n σ = true) : cascadeRemAt U es m σ = true := by
  have hstep : ∀ k, cascadeRemAt U es (k + 1) σ = true → cascadeRemAt U es k σ = true := by
    intro k hk
    dsimp only [cascadeRemAt] at hk
    cases hget : es[k]? with
    | none => rw [hget] at hk; exact hk
    | some e => rw [hget] at hk; exact cascadeStepU_imp hk
  induction hmn with
  | refl => exact hn
  | @step n' _ ih => exact ih (hstep n' hn)

private lemma cascadeStageUp_spec {ι : Type*} [DecidableEq ι] {U : Finset ι → Bool}
    {es : List ι} {σ β : Finset ι} (hup : cascadeUpFrom U es σ = some β) :
    ∃ (hk : cascadeStageUp U es σ < es.length),
      es[cascadeStageUp U es σ] ∉ σ ∧
      β = insert es[cascadeStageUp U es σ] σ ∧
      cascadeRemAt U es (cascadeStageUp U es σ) σ = true ∧
      cascadeRemAt U es (cascadeStageUp U es σ) β = true := by
  induction es generalizing U with
  | nil => simp [cascadeUpFrom] at hup
  | cons e es ih =>
    dsimp only [cascadeUpFrom] at hup
    dsimp only [cascadeStageUp]
    split_ifs at hup with hc
    · simp only [hc, ↓reduceIte]
      cases hup
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      exact ⟨by simp, hc.1.2, rfl, hc.1.1, hc.2⟩
    · have hcF : (U σ && !(e ∈ σ) && U (insert e σ)) = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hk, hnot, hβ, hremσ, hremβ⟩ := ih hup
      refine ⟨by simpa using Nat.succ_lt_succ hk, ?_, ?_, ?_, ?_⟩
      · simpa using hnot
      · simpa using hβ
      · simpa [cascadeRemAt_cons_succ] using hremσ
      · simpa [cascadeRemAt_cons_succ] using hremβ

private lemma cascadeRemAt_length_iff {ι : Type*} [DecidableEq ι] {U : Finset ι → Bool}
    {es : List ι} {σ : Finset ι} :
    cascadeRemAt U es es.length σ = true ↔
      U σ = true ∧ cascadeUpFrom U es σ = none ∧ cascadeDownFrom U es σ = none := by
  induction es generalizing U with
  | nil => simp [cascadeUpFrom, cascadeDownFrom]
  | cons e es ih =>
    rw [List.length_cons, cascadeRemAt_cons_succ]
    rw [ih (U := cascadeStepU e U)]
    dsimp only [cascadeUpFrom, cascadeDownFrom]
    by_cases hU : U σ = true
    · by_cases he : e ∈ σ
      · by_cases hUe : U (σ.erase e) = true
        · simp [cascadeStepU, hU, he, hUe]
        · have hUeF : U (σ.erase e) = false := Bool.eq_false_iff.mpr hUe
          simp [cascadeStepU, hU, he, hUeF]
      · by_cases hUe : U (insert e σ) = true
        · simp [cascadeStepU, hU, he, hUe]
        · have hUeF : U (insert e σ) = false := Bool.eq_false_iff.mpr hUe
          simp [cascadeStepU, hU, he, hUeF]
    · have hUF : U σ = false := Bool.eq_false_iff.mpr hU
      simp [cascadeStepU, hUF]

private lemma exists_mem_notMem_step {ι : Type*} {c : ℕ → Finset ι} {e : ι} {a : ℕ}
    (hin : e ∈ c a) : ∀ r : ℕ, e ∉ c (a + r) → ∃ s, e ∈ c s ∧ e ∉ c (s + 1)
  | 0, hout => (hout hin).elim
  | r + 1, hout => by
    by_cases hmid : e ∈ c (a + r)
    · exact ⟨a + r, hmid, hout⟩
    · exact exists_mem_notMem_step hin r hmid

/-- Every sequential element-order matching cascade produces an acyclic gradient vector field. -/
theorem cascadeDV_isGradientVectorField {ι : Type*} [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (base : Finset ι → Bool)
    (hbase : ∀ σ, base σ = true → σ ∈ K) (hmem : ∀ σ, σ ∉ K → base σ = false)
    (es : List ι) :
    (cascadeDV K base hbase hmem es).IsGradientVectorField := by
  set V := cascadeDV K base hbase hmem es
  intro C hC hC_len hC_closed
  set m := C.length - 1
  have hm : 1 ≤ m := by omega
  have hCm : C[m]'(by omega) = C[0]'(by omega) := by
    have hl := hC_closed
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero] at hl
    exact hl
  let c : ℕ → Finset ι :=
    fun t ↦ C[t % m]'(Nat.lt_of_lt_of_le (Nat.mod_lt t (by omega)) (by omega))
  have hc_per : ∀ t, c (t + m) = c t := fun t ↦ by simp [c, Nat.add_mod_right]
  have hc_step : ∀ t, V.GradStep (c t) (c (t + 1)) := by
    intro t
    have hrm : t % m < m := Nat.mod_lt t (by omega)
    by_cases hr1 : t % m + 1 < m
    · have hmod : (t + 1) % m = t % m + 1 := by rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hr1]
      dsimp only [c]; simp only [hmod]
      exact List.isChain_iff_getElem.mp hC.2.2 (t % m) (by omega)
    · have hr_eq : t % m = m - 1 := by omega
      have hmod : (t + 1) % m = 0 := by
        rw [← Nat.mod_add_mod, hr_eq, Nat.sub_add_cancel hm, Nat.mod_self]
      dsimp only [c]; simp only [hr_eq, hmod]; rw [← hCm]
      convert List.isChain_iff_getElem.mp hC.2.2 (m - 1) (by omega) using 2; omega
  let stage : Finset ι → ℕ := cascadeStageUp base es
  obtain ⟨t₀, _, ht₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m))
    (fun t ↦ stage (c t.1)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hmin : ∀ t : ℕ, stage (c t₀.1) ≤ stage (c t) := fun t ↦ by
    have hmod : c t = c (t % m) := by simp [c]
    rw [hmod]
    exact ht₀_min ⟨t % m, Nat.mod_lt t (by omega)⟩ (Finset.mem_univ _)
  set k := stage (c t₀.1)
  obtain ⟨β₀, hup₀, hface₀, hne₀⟩ := hc_step t₀.1
  obtain ⟨hk_lt, hek_not, hβ₀_eq, _, _⟩ := cascadeStageUp_spec (U := base) (es := es) hup₀
  have hek_in_next : es[k] ∈ c (t₀.1 + 1) := by
    obtain ⟨x, hxβ, hxc⟩ := isCodimOneFace_iff_exists_erase.mp hface₀
    have hx_ne : x ≠ es[k] := fun heq ↦ hne₀ (by rw [hxc, heq, hβ₀_eq, erase_insert hek_not])
    rw [hxc]; exact mem_erase.mpr ⟨hx_ne.symm, hβ₀_eq ▸ mem_insert_self _ _⟩
  have hek_out_end : es[k] ∉ c (t₀.1 + 1 + (m - 1)) := by
    have heq : t₀.1 + 1 + (m - 1) = t₀.1 + m := by omega
    rw [heq, hc_per]; exact hek_not
  obtain ⟨s, hes_in, hes_out⟩ := exists_mem_notMem_step hek_in_next (m - 1) hek_out_end
  obtain ⟨βs, hup_s, hface_s, _⟩ := hc_step s
  obtain ⟨hj_lt, hej_not, hβs_eq, _, hremβ⟩ := cascadeStageUp_spec (U := base) (es := es) hup_s
  set j := stage (c s)
  have hkj_le : k ≤ j := hmin s
  have hjk_ne : j ≠ k := fun heq ↦ hej_not (by
    have hidx : es[cascadeStageUp base es (c s)] = es[k] := by congr 1
    exact hidx ▸ hes_in)
  have hkj : k + 1 ≤ j := by omega
  have hrem_k1 : cascadeRemAt base es (k + 1) βs = true :=
    cascadeRemAt_antitone base es hkj hremβ
  have hrem_k : cascadeRemAt base es k βs = true :=
    cascadeRemAt_antitone base es (by omega) hremβ
  have hcs1_eq : c (s + 1) = βs.erase es[k] := by
    have hsub : c (s + 1) ⊆ βs.erase es[k] := fun y hy ↦
      mem_erase.mpr ⟨fun heq ↦ hes_out (heq ▸ hy), hface_s.1.1 hy⟩
    have hek_βs : es[k] ∈ βs := hβs_eq ▸ mem_insert_of_mem hes_in
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_erase_of_mem hek_βs, hface_s.2]
    omega
  have hrem_cs1_false : cascadeRemAt base es k (c (s + 1)) = false := by
    have hk_lt' : k < es.length := hk_lt
    dsimp only [cascadeRemAt] at hrem_k1
    rw [List.getElem?_eq_getElem hk_lt'] at hrem_k1
    dsimp only [cascadeStepU] at hrem_k1
    have hek_βs : es[k] ∈ βs := hβs_eq ▸ mem_insert_of_mem hes_in
    simp only [hrem_k, ↓reduceIte, hek_βs, Bool.not_eq_true'] at hrem_k1
    rwa [hcs1_eq]
  obtain ⟨β', hup', _, _⟩ := hc_step (s + 1)
  obtain ⟨_, _, _, hrem_cs1_true, _⟩ := cascadeStageUp_spec (U := base) (es := es) hup'
  have hle_next : k ≤ stage (c (s + 1)) := hmin (s + 1)
  have htrue := cascadeRemAt_antitone base es hle_next hrem_cs1_true
  rw [hrem_cs1_false] at htrue
  exact Bool.false_ne_true htrue

end

end ElementCascade

/-! ### 2. The matching complex $M_7$ and named simplices -/

section MatchingComplexM7

@[expose] public section

/-- Grid vertex $v_{11}$ of $K_7$ (`0 : Fin 7`). -/
abbrev v11 : Fin 7 := 0
/-- Grid vertex $v_{12}$ of $K_7$ (`1 : Fin 7`). -/
abbrev v12 : Fin 7 := 1
/-- Grid vertex $v_{13}$ of $K_7$ (`2 : Fin 7`). -/
abbrev v13 : Fin 7 := 2
/-- Grid vertex $v_{21}$ of $K_7$ (`3 : Fin 7`). -/
abbrev v21 : Fin 7 := 3
/-- Grid vertex $v_{22}$ of $K_7$ (`4 : Fin 7`). -/
abbrev v22 : Fin 7 := 4
/-- Grid vertex $v_{23}$ of $K_7$ (`5 : Fin 7`). -/
abbrev v23 : Fin 7 := 5
/-- Grid vertex $v_{31}$ of $K_7$ (`6 : Fin 7`). -/
abbrev v31 : Fin 7 := 6

/-- The complete graph $K_7$ on `Fin 7`. -/
abbrev K7 : SimpleGraph (Fin 7) := ⊤

/-- The matching complex $M_7$ of $K_7$. -/
abbrev M7 : AbstractSimplicialComplex K7.edgeSet := K7.matchingComplex

/-- Edge constructor `{u, v}` in `K7.edgeSet`. -/
abbrev mkEdge (u v : Fin 7) (h : u ≠ v := by decide) : K7.edgeSet := ⟨s(u, v), h⟩

/-- Computable membership test for `M7` via pairwise endpoint disjointness. -/
def isMatching7 (σ : Finset K7.edgeSet) : Bool :=
  decide (σ.Nonempty ∧ ∀ e₁ ∈ σ, ∀ e₂ ∈ σ, e₁ ≠ e₂ → Disjoint e₁.1.toFinset e₂.1.toFinset)

/-- Critical `0`-simplex edge `e12_13 = {v12, v13}` of `mStar`. -/
abbrev e12_13 : K7.edgeSet := mkEdge v12 v13

/-- Critical `2`-simplex $\eta_1 = \{(v_{12}, v_{22}), (v_{13}, v_{23}), (v_{21}, v_{31})\}$. -/
abbrev eta1 : Finset K7.edgeSet := {mkEdge v12 v22, mkEdge v13 v23, mkEdge v21 v31}

/-- Critical `2`-simplex $\eta_2 = \{(v_{11}, v_{22}), (v_{12}, v_{21}), (v_{23}, v_{31})\}$. -/
abbrev eta2 : Finset K7.edgeSet := {mkEdge v11 v22, mkEdge v12 v21, mkEdge v23 v31}

/-- Critical `2`-simplex $\eta_3 = \{(v_{21}, v_{31}), (v_{11}, v_{22}), (v_{12}, v_{23})\}$. -/
abbrev eta3 : Finset K7.edgeSet := {mkEdge v21 v31, mkEdge v11 v22, mkEdge v12 v23}

/-- Critical `1`-simplex $\sigma_1 = \{(v_{11}, v_{12}), (v_{21}, v_{22})\}$. -/
abbrev sigma1 : Finset K7.edgeSet := {mkEdge v11 v12, mkEdge v21 v22}

/-- Critical `1`-simplex $\sigma_2 = \{(v_{11}, v_{12}), (v_{21}, v_{23})\}$. -/
abbrev sigma2 : Finset K7.edgeSet := {mkEdge v11 v12, mkEdge v21 v23}

/-- Critical `1`-simplex $\sigma_3 = \{(v_{21}, v_{22}), (v_{11}, v_{13})\}$. -/
abbrev sigma3 : Finset K7.edgeSet := {mkEdge v21 v22, mkEdge v11 v13}

/-- Critical `1`-simplex $\sigma_4 = \{(v_{11}, v_{13}), (v_{21}, v_{23})\}$. -/
abbrev sigma4 : Finset K7.edgeSet := {mkEdge v11 v13, mkEdge v21 v23}

/-- The six block-internal edges defining $\mathcal{M}$ on $M_7$. -/
abbrev mSeq : List K7.edgeSet :=
  [ mkEdge v12 v13, mkEdge v11 v12, mkEdge v11 v13,
    mkEdge v22 v23, mkEdge v21 v22, mkEdge v21 v23 ]

/-- The nine edges defining $\mathcal{M}^*$ on $M_7$. -/
abbrev mStarSeq : List K7.edgeSet :=
  mSeq ++ [mkEdge v13 v31, mkEdge v12 v31, mkEdge v11 v31]

end

public section

/-- Equivalence between `isMatching7 σ = true` and `σ ∈ M7`. -/
@[simp]
theorem isMatching7_eq_true_iff {σ : Finset K7.edgeSet} :
    isMatching7 σ = true ↔ σ ∈ M7 := by
  rw [SimpleGraph.mem_matchingComplex_iff_disjoint_toFinset]
  simp only [isMatching7, decide_eq_true_eq]

private lemma isMatching7_imp_mem {σ : Finset K7.edgeSet} (h : isMatching7 σ = true) : σ ∈ M7 :=
  isMatching7_eq_true_iff.mp h

private lemma isMatching7_eq_false_of_notMem {σ : Finset K7.edgeSet} (h : σ ∉ M7) :
    isMatching7 σ = false :=
  Bool.eq_false_iff.mpr fun ht ↦ h (isMatching7_eq_true_iff.mp ht)

/-- The base gradient vector field $\mathcal{M}$ on $M_7$. -/
def mField : DiscreteVectorField M7 :=
  cascadeDV M7 isMatching7 (fun _ ↦ isMatching7_imp_mem)
    (fun _ ↦ isMatching7_eq_false_of_notMem) mSeq

/-- The extended gradient vector field $\mathcal{M}^*$ on $M_7$ from `[mms]`. -/
def mStar : DiscreteVectorField M7 :=
  cascadeDV M7 isMatching7 (fun _ ↦ isMatching7_imp_mem)
    (fun _ ↦ isMatching7_eq_false_of_notMem) mStarSeq

/-- Upward evaluation equation for `mStar`. -/
@[simp]
theorem mStar_up_apply (σ : Finset K7.edgeSet) :
    mStar.up σ = cascadeUpFrom isMatching7 mStarSeq σ := by
  rfl

/-- Downward evaluation equation for `mStar`. -/
@[simp]
theorem mStar_down_apply (σ : Finset K7.edgeSet) :
    mStar.down σ = cascadeDownFrom isMatching7 mStarSeq σ := by
  rfl

/-- Criticality characterization for `mStar` via `cascadeRemAt`. -/
theorem isCritical_mStar_iff_remAt (σ : Finset K7.edgeSet) :
    mStar.IsCritical σ ↔ cascadeRemAt isMatching7 mStarSeq 9 σ = true := by
  rw [DiscreteVectorField.isCritical_iff, mStar_up_apply, mStar_down_apply,
    ← isMatching7_eq_true_iff]
  simpa [mStarSeq, mSeq] using (cascadeRemAt_length_iff (U := isMatching7) (es := mStarSeq)).symm

/-- `mField` is a gradient vector field on $M_7$. -/
theorem mField_isGradientVectorField : mField.IsGradientVectorField :=
  cascadeDV_isGradientVectorField M7 isMatching7 (fun _ ↦ isMatching7_imp_mem)
    (fun _ ↦ isMatching7_eq_false_of_notMem) mSeq

/-- `mStar` is a gradient vector field on $M_7$. -/
theorem mStar_isGradientVectorField : mStar.IsGradientVectorField :=
  cascadeDV_isGradientVectorField M7 isMatching7 (fun _ ↦ isMatching7_imp_mem)
    (fun _ ↦ isMatching7_eq_false_of_notMem) mStarSeq

end

end MatchingComplexM7

end Papers.arxiv_2505_01477
