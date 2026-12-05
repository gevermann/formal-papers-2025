module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Yi Lai, Pei-Hao Liou, Yingkai Ouyang,
   "Fault-Tolerant Quantum Error Correction for Constant-Excitation Stabilizer Codes under
   Coherent Noise", arXiv:2507.10395 (v2), https://arxiv.org/abs/2507.10395v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.FixedWeightSubspace
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2507_10395.CircuitGates
public import Papers.arxiv_2507_10395.CoherentNoiseTwirling
public import Papers.arxiv_2507_10395.CoherentPropagation
public import Papers.arxiv_2507_10395.PauliGroup

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Extended Stabilizer Circuit Simulation with Coherent Errors

Formalization of the extended stabilizer simulation state, operator invariant, phase merging,
unitary update soundness (`Pauli`, CC error layers, `{CX, C_0X, CZ, C_0Z}`), and Born-rule
collapse under $X$-basis measurement. Coherent-error measurement twirling is formalized in
`MeasurementTwirling.lean`.

## Main declarations

- `pauliXBool`, `pauliXBool_comp_multiZRot`, `pauliZBool_comp_multiZRot`
- `CoherentTerm`, `CoherentTerm.toLinearMap`, `coherentTerm_commute`, `multiZRot_comp_same`,
  `coherentTerm_comp_same_supp`, `coherentListOp`, `insertCoherentTerm`, `mergeCoherentList`,
  `coherentListOp_mergeCoherentList`, `mergeCoherentList_pairwise_ne`
- `ExtStabState`, `ExtStabState.init`, `ExtStabState.toLinearMap`, `ExtStabState.applyPauli`,
  `applyPauli_sound`, `sin_sq_neg`, `ccLayerTerms`, `ExtStabState.applyCCLayer`,
  `applyCCLayer_sound`, `TwoQubitGate`, `updatePauliTwoQubit`, `updateCoherentTerm`,
  `ExtStabState.applyTwoQubitGate`, `applyTwoQubitGate_sound`
- `xBasisProj`, `xBasisProj_measure_same`, `norm_sq_xBasisProj_measure_same`,
  `xBasisProj_measure_flip`, `norm_sq_xBasisProj_measure_flip`,
  `xBasisProj_measure_born_probs_add`

## Source correspondence

- `arXiv:2507.10395v2`, Section VI, Algorithm 2, and Appendix `\label{sec:sim_algorithms}`
  (lines 3052–3125).
-/

public section
open scoped BigOperators InnerProductSpace
namespace Papers.arxiv_2507_10395

local notation "QS" => QuantumInformation.QubitSpace

/-- Pure-$X$ Pauli operator $X^{\mathbf{a}} \in \mathcal{G}_n$ supported on $\mathbf{a}$. -/
def pauliXBool {n : ℕ} (a : Fin n → Bool) : PauliOp n := ⟨0, a, fun _ ↦ false⟩

lemma pauliXBool_def {n : ℕ} (a : Fin n → Bool) :
    pauliXBool a = ⟨0, a, fun _ ↦ false⟩ := by rfl
@[simp, grind =] lemma pauliXBool_phase {n : ℕ} (a : Fin n → Bool) :
    (pauliXBool a).phase = 0 := by rfl
@[simp, grind =] lemma pauliXBool_xVec {n : ℕ} (a : Fin n → Bool) (j : Fin n) :
    (pauliXBool a).xVec j = a j := by rfl
@[simp, grind =] lemma pauliXBool_zVec {n : ℕ} (a : Fin n → Bool) (j : Fin n) :
    (pauliXBool a).zVec j = false := by rfl
@[simp] lemma pauliXBool_false (n : ℕ) : pauliXBool (fun _ : Fin n ↦ false) = 1 := by
  ext <;> simp [pauliXBool_def]
@[simp] lemma pauliZBool_false (n : ℕ) : pauliZBool (fun _ : Fin n ↦ false) = 1 := by
  ext <;> simp [pauliZBool_def]
lemma pauliXBool_mul {n : ℕ} (a₁ a₂ : Fin n → Bool) :
    pauliXBool a₁ * pauliXBool a₂ = pauliXBool (fun j ↦ xor (a₁ j) (a₂ j)) := by
  ext <;> simp [pauliXBool_def]
lemma pauliZBool_mul {n : ℕ} (b₁ b₂ : Fin n → Bool) :
    pauliZBool b₁ * pauliZBool b₂ = pauliZBool (fun j ↦ xor (b₁ j) (b₂ j)) := by
  ext <;> simp [pauliZBool_def]
lemma pauliXBool_toLinearMap_apply {n : ℕ} (a : Fin n → Bool) (ψ : QS n) (y : Fin n → Bool) :
    ((pauliXBool a).toLinearMap ψ).ofLp y = ψ.ofLp (fun j ↦ xor (y j) (a j)) := by
  rw [PauliOp.toLinearMap_apply, pauliXBool_phase, phaseFactor_zero, one_mul]
  have h0 : (Finset.univ.filter fun j : Fin n ↦
      (pauliXBool a).zVec j && xor (y j) ((pauliXBool a).xVec j)).card = 0 := by simp
  rw [h0, pow_zero, one_mul]; rfl

private lemma zParitySign_eq_prod {n : ℕ} (c y : Fin n → Bool) :
    zParitySign c y = ∏ k : Fin n, if c k then QuantumInformation.bitSpin (y k) else 1 := by
  rw [zParitySign_def]; let s := Finset.univ.filter fun j : Fin n ↦ c j && y j
  have hp : (if Even s.card then (1 : ℝ) else -1) = (-1 : ℝ) ^ s.card := by
    rcases Nat.even_or_odd s.card with he | ho
    · rw [ite_eq_left he, he.neg_one_pow]
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), ho.neg_one_pow]
  change (if Even s.card then (1 : ℝ) else -1) = _
  rw [hp, Finset.card_filter, ← Finset.prod_pow_eq_pow_sum Finset.univ]
  refine Finset.prod_congr rfl fun k _ ↦ ?_; cases c k <;> cases y k <;> simp

private lemma zParitySign_xor_right {n : ℕ} (c y x : Fin n → Bool) :
    zParitySign c (fun j ↦ xor (y j) (x j)) = zParitySign c x * zParitySign c y := by
  rw [zParitySign_eq_prod, zParitySign_eq_prod, zParitySign_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; cases c j <;> cases y j <;> cases x j <;> simp

private lemma zParitySign_xor_left {n : ℕ} (b₁ b₂ y : Fin n → Bool) :
    zParitySign (fun j ↦ xor (b₁ j) (b₂ j)) y = zParitySign b₁ y * zParitySign b₂ y := by
  rw [zParitySign_eq_prod, zParitySign_eq_prod, zParitySign_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; cases b₁ j <;> cases b₂ j <;> cases y j <;> simp

private lemma zParitySign_pm_one {n : ℕ} (c y : Fin n → Bool) :
    zParitySign c y = 1 ∨ zParitySign c y = -1 := by rw [zParitySign_def]; split_ifs <;> simp

private lemma zParitySign_bitFlip_local {n : ℕ} (c : Fin n → Bool) (j : Fin n)
    (y : Fin n → Bool) : zParitySign c (QuantumInformation.bitFlip j y) =
      (if c j then (-1 : ℝ) else 1) * zParitySign c y := by
  have hbf : QuantumInformation.bitFlip j y = fun k ↦ xor (y k) (singleMask j k) := by
    ext k; by_cases hk : k = j
    · subst hk; simp [QuantumInformation.bitFlip_same]
    · simp [QuantumInformation.bitFlip_ne y hk, hk]
  rw [hbf, zParitySign_xor_right]; congr 1
  rw [zParitySign_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h1 : (∏ k ∈ Finset.univ.erase j,
      if c k then QuantumInformation.bitSpin (singleMask j k) else 1) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by rw [singleMask_ne (Finset.ne_of_mem_erase hk)]; simp
  rw [h1, mul_one, singleMask_self]; cases c j <;> simp

private lemma zParitySign_cnotPerm_local {n : ℕ} {ctrl tgt : Fin n} (h : ctrl ≠ tgt)
    (c y : Fin n → Bool) : zParitySign c (cnotPerm ctrl tgt y) =
      zParitySign (if c tgt then Function.update c ctrl (!c ctrl) else c) y := by
  have hcnot : cnotPerm ctrl tgt y = if y ctrl then QuantumInformation.bitFlip tgt y else y := by
    ext k; rw [cnotPerm_apply]; by_cases hy : y ctrl <;> simp [h, hy]
  rw [hcnot]; by_cases hct : c tgt
  · simp only [hct, ↓reduceIte]
    have hdiff : zParitySign (Function.update c ctrl (!c ctrl)) y =
        QuantumInformation.bitSpin (y ctrl) * zParitySign c y := by
      rw [zParitySign_eq_prod, zParitySign_eq_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ctrl),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ctrl), Function.update_self]
      have hr : (∏ k ∈ Finset.univ.erase ctrl, if Function.update c ctrl (!c ctrl) k then
            QuantumInformation.bitSpin (y k) else 1) =
          ∏ k ∈ Finset.univ.erase ctrl, if c k then QuantumInformation.bitSpin (y k) else 1 :=
        Finset.prod_congr rfl fun k hk ↦ by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hr, ← mul_assoc]; congr 1; cases c ctrl <;> cases y ctrl <;> simp
    rw [hdiff]; cases hyc : y ctrl <;> simp [zParitySign_bitFlip_local, hct]
  · simp only [hct, Bool.false_eq_true, ↓reduceIte]
    cases hyc : y ctrl <;> simp [zParitySign_bitFlip_local, hct]

/-- Conjugating $\exp(i\phi Z^{\mathbf{c}})$ by $X^{\mathbf{x}}$ scales $\phi$ by
$(-1)^{\mathbf{c} \cdot \mathbf{x}}$. -/
theorem pauliXBool_comp_multiZRot {n : ℕ} (x c : Fin n → Bool) (φ : ℝ) :
    (pauliXBool x).toLinearMap ∘ₗ multiZRot c φ =
      multiZRot c (zParitySign c x * φ) ∘ₗ (pauliXBool x).toLinearMap := by
  ext ψ y; simp only [LinearMap.comp_apply, pauliXBool_toLinearMap_apply, multiZRot_apply,
    zParitySign_xor_right]; congr 2; push_cast; ring

/-- Every pure-$Z$ Pauli operator $Z^{\mathbf{z}}$ commutes with $\exp(i\phi Z^{\mathbf{c}})$. -/
theorem pauliZBool_comp_multiZRot {n : ℕ} (z c : Fin n → Bool) (φ : ℝ) :
    (pauliZBool z).toLinearMap ∘ₗ multiZRot c φ =
      multiZRot c φ ∘ₗ (pauliZBool z).toLinearMap := by
  ext ψ y; simp only [LinearMap.comp_apply, pauliZBool_toLinearMap_apply, multiZRot_apply]; ring

/-- Tracked multi-qubit coherent $Z$-rotation term $(\phi, \mathbf{c})$. -/
@[ext] structure CoherentTerm (N : ℕ) where
  /-- Real rotation angle $\phi \in \mathbb{R}$. -/
  phase : ℝ
  /-- Boolean support vector $\mathbf{c} : \mathrm{Fin}\,N \to \mathrm{Bool}$. -/
  supp : Fin N → Bool

/-- Unitary operator $\exp(i\phi Z^{\mathbf{c}})$ associated with a `CoherentTerm`. -/
noncomputable def CoherentTerm.toLinearMap {N : ℕ} (t : CoherentTerm N) : QS N →ₗ[ℂ] QS N :=
  multiZRot t.supp t.phase

lemma CoherentTerm.toLinearMap_def {N : ℕ} (t : CoherentTerm N) :
    t.toLinearMap = multiZRot t.supp t.phase := by rfl
@[simp, grind =] lemma CoherentTerm.toLinearMap_apply {N : ℕ} (t : CoherentTerm N)
    (ψ : QS N) (y : Fin N → Bool) : (t.toLinearMap ψ).ofLp y =
      Complex.exp (Complex.I * (t.phase : ℂ) * (zParitySign t.supp y : ℂ)) * ψ.ofLp y := by
  rw [CoherentTerm.toLinearMap_def, multiZRot_apply]

/-- Any two coherent $Z$-rotation terms commute pairwise. -/
theorem coherentTerm_commute {N : ℕ} (t₁ t₂ : CoherentTerm N) :
    t₁.toLinearMap ∘ₗ t₂.toLinearMap = t₂.toLinearMap ∘ₗ t₁.toLinearMap := by
  ext ψ y; simp only [LinearMap.comp_apply, CoherentTerm.toLinearMap_apply]; ring

/-- Composing two coherent $Z^{\mathbf{c}}$-rotations with the same support sums their phases. -/
theorem multiZRot_comp_same {N : ℕ} (c : Fin N → Bool) (φ₁ φ₂ : ℝ) :
    multiZRot c φ₁ ∘ₗ multiZRot c φ₂ = multiZRot c (φ₁ + φ₂) := by
  exact (multiZRot_add c φ₁ φ₂).symm

/-- Product of coherent terms with equal support merges into one summed-phase term. -/
theorem coherentTerm_comp_same_supp {N : ℕ} {t₁ t₂ : CoherentTerm N} (h : t₁.supp = t₂.supp) :
    t₁.toLinearMap ∘ₗ t₂.toLinearMap =
      CoherentTerm.toLinearMap ⟨t₁.phase + t₂.phase, t₁.supp⟩ := by
  simp only [CoherentTerm.toLinearMap_def, ← h, multiZRot_comp_same]

/-- Ordered composition $\prod_{t \in \mathcal{E}} \exp(i t.\phi Z^{t.\mathbf{c}})$. -/
noncomputable def coherentListOp {N : ℕ} (es : List (CoherentTerm N)) : QS N →ₗ[ℂ] QS N :=
  es.foldr (fun t acc ↦ t.toLinearMap ∘ₗ acc) LinearMap.id

lemma coherentListOp_def {N : ℕ} (es : List (CoherentTerm N)) :
    coherentListOp es = es.foldr (fun t acc ↦ t.toLinearMap ∘ₗ acc) LinearMap.id := by rfl
@[simp] lemma coherentListOp_nil (N : ℕ) :
    coherentListOp ([] : List (CoherentTerm N)) = LinearMap.id := by rfl
@[simp] lemma coherentListOp_cons {N : ℕ} (t : CoherentTerm N) (es : List (CoherentTerm N)) :
    coherentListOp (t :: es) = t.toLinearMap ∘ₗ coherentListOp es := by rfl
@[simp] lemma coherentListOp_append {N : ℕ} (es₁ es₂ : List (CoherentTerm N)) :
    coherentListOp (es₁ ++ es₂) = coherentListOp es₁ ∘ₗ coherentListOp es₂ := by
  induction es₁ with | nil => simp | cons t rest ih => simp [ih, LinearMap.comp_assoc]

lemma coherentListOp_comm_pauliZBool {N : ℕ} (es : List (CoherentTerm N)) (z : Fin N → Bool) :
    (pauliZBool z).toLinearMap ∘ₗ coherentListOp es =
      coherentListOp es ∘ₗ (pauliZBool z).toLinearMap := by
  induction es with | nil => simp | cons t rest ih =>
    rw [coherentListOp_cons, ← LinearMap.comp_assoc, CoherentTerm.toLinearMap_def,
      pauliZBool_comp_multiZRot, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

lemma coherentListOp_comm_ccErrorOp {N : ℕ} (es : List (CoherentTerm N)) (θ : ℝ) :
    ccErrorOp N θ ∘ₗ coherentListOp es = coherentListOp es ∘ₗ ccErrorOp N θ := by
  induction es with | nil => simp | cons t rest ih =>
    rw [coherentListOp_cons, ← LinearMap.comp_assoc, CoherentTerm.toLinearMap_def,
      ccErrorOp_comp_multiZRot, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

lemma pauliXBool_comp_coherentListOp {N : ℕ} (x : Fin N → Bool) (es : List (CoherentTerm N)) :
    (pauliXBool x).toLinearMap ∘ₗ coherentListOp es =
      coherentListOp (es.map fun t ↦ ⟨zParitySign t.supp x * t.phase, t.supp⟩) ∘ₗ
        (pauliXBool x).toLinearMap := by
  induction es with | nil => simp | cons t rest ih =>
    rw [coherentListOp_cons, List.map_cons, coherentListOp_cons, ← LinearMap.comp_assoc,
      CoherentTerm.toLinearMap_def, pauliXBool_comp_multiZRot, LinearMap.comp_assoc, ih,
      ← LinearMap.comp_assoc, CoherentTerm.toLinearMap_def]

/-- Insert a coherent term `t`, summing phases if an entry with identical support exists. -/
def insertCoherentTerm {N : ℕ} (t : CoherentTerm N) :
    List (CoherentTerm N) → List (CoherentTerm N)
  | [] => [t]
  | s :: rest => if t.supp = s.supp then ⟨s.phase + t.phase, s.supp⟩ :: rest
      else s :: insertCoherentTerm t rest

@[simp] lemma insertCoherentTerm_nil {N : ℕ} (t : CoherentTerm N) :
    insertCoherentTerm t [] = [t] := by rfl
@[simp] lemma insertCoherentTerm_cons {N : ℕ} (t s : CoherentTerm N)
    (rest : List (CoherentTerm N)) : insertCoherentTerm t (s :: rest) =
      if t.supp = s.supp then ⟨s.phase + t.phase, s.supp⟩ :: rest
      else s :: insertCoherentTerm t rest := by rfl

/-- Merge all coherent terms sharing identical support vectors by summing their phases. -/
def mergeCoherentList {N : ℕ} : List (CoherentTerm N) → List (CoherentTerm N)
  | [] => []
  | t :: rest => insertCoherentTerm t (mergeCoherentList rest)

@[simp] lemma mergeCoherentList_nil (N : ℕ) :
    mergeCoherentList ([] : List (CoherentTerm N)) = [] := by rfl
@[simp] lemma mergeCoherentList_cons {N : ℕ} (t : CoherentTerm N) (rest : List (CoherentTerm N)) :
    mergeCoherentList (t :: rest) = insertCoherentTerm t (mergeCoherentList rest) := by rfl

/-- Inserting and merging a coherent term preserves `coherentListOp`. -/
theorem coherentListOp_insertCoherentTerm {N : ℕ} (t : CoherentTerm N)
    (es : List (CoherentTerm N)) :
    coherentListOp (insertCoherentTerm t es) = coherentListOp (t :: es) := by
  induction es with | nil => simp | cons s rest ih =>
    simp only [insertCoherentTerm_cons]; split_ifs with h
    · rw [coherentListOp_cons, coherentListOp_cons, coherentListOp_cons, ← LinearMap.comp_assoc,
        ← coherentTerm_comp_same_supp h.symm, coherentTerm_commute s t, LinearMap.comp_assoc]
    · rw [coherentListOp_cons, ih, coherentListOp_cons, coherentListOp_cons, coherentListOp_cons,
        ← LinearMap.comp_assoc, coherentTerm_commute s t, LinearMap.comp_assoc]

/-- Merging same-support coherent terms in a list preserves `coherentListOp` identically. -/
theorem coherentListOp_mergeCoherentList {N : ℕ} (es : List (CoherentTerm N)) :
    coherentListOp (mergeCoherentList es) = coherentListOp es := by
  induction es with | nil => simp | cons t rest ih =>
    rw [mergeCoherentList_cons, coherentListOp_insertCoherentTerm, coherentListOp_cons, ih,
      coherentListOp_cons]

/-- Every consecutive pair in `mergeCoherentList es` has strictly distinct support vectors. -/
theorem mergeCoherentList_pairwise_ne {N : ℕ} (es : List (CoherentTerm N)) :
    List.Pairwise (fun a b ↦ a.supp ≠ b.supp) (mergeCoherentList es) := by
  have hmem : ∀ (t s : CoherentTerm N) (l : List (CoherentTerm N)),
      s ∈ insertCoherentTerm t l → s.supp = t.supp ∨ ∃ u ∈ l, s.supp = u.supp := by
    intro t s l hs; induction l with
    | nil =>
      simp only [insertCoherentTerm_nil, List.mem_singleton] at hs; exact Or.inl (by rw [hs])
    | cons u rest ih =>
      simp only [insertCoherentTerm_cons] at hs; split_ifs at hs with h
      · rcases List.mem_cons.mp hs with hsu | hr
        · exact Or.inl (by rw [hsu, h])
        · exact Or.inr ⟨s, List.mem_cons_of_mem u hr, rfl⟩
      · rcases List.mem_cons.mp hs with hsu | hr
        · exact Or.inr ⟨u, List.mem_cons_self, by rw [hsu]⟩
        · rcases ih hr with ht | ⟨w, hw, hsw⟩
          · exact Or.inl ht
          · exact Or.inr ⟨w, List.mem_cons_of_mem u hw, hsw⟩
  have hins : ∀ (t : CoherentTerm N) {l : List (CoherentTerm N)},
      List.Pairwise (fun a b ↦ a.supp ≠ b.supp) l →
      List.Pairwise (fun a b ↦ a.supp ≠ b.supp) (insertCoherentTerm t l) := by
    intro t l hp; induction l with | nil => simp | cons s rest ih =>
      rw [List.pairwise_cons] at hp; simp only [insertCoherentTerm_cons]; split_ifs with h
      · exact List.pairwise_cons.mpr ⟨fun u hu heq ↦ hp.1 u hu heq, hp.2⟩
      · refine List.pairwise_cons.mpr ⟨fun u hu heq ↦ ?_, ih hp.2⟩
        rcases hmem t u rest hu with hut | ⟨w, hw, huw⟩
        · exact h (hut ▸ heq.symm)
        · exact hp.1 w hw (huw ▸ heq)
  induction es with | nil => simp | cons t rest ih => exact hins t ih

/-- Classical extended stabilizer state tracking Pauli $X$/$Z$ vectors and coherent terms. -/
@[ext] structure ExtStabState (N : ℕ) where
  /-- Binary Pauli-$X$ tracking vector $\mathbf{a} : \mathrm{Fin}\,N \to \mathrm{Bool}$. -/
  aVec : Fin N → Bool
  /-- Binary Pauli-$Z$ tracking vector $\mathbf{b} : \mathrm{Fin}\,N \to \mathrm{Bool}$. -/
  bVec : Fin N → Bool
  /-- Tracked list $\mathcal{E}$ of coherent $Z$-rotation terms $(\phi, \mathbf{c})$. -/
  coherent : List (CoherentTerm N)

/-- Initial extended stabilizer state with zero Pauli error vectors and empty coherent list. -/
def ExtStabState.init (N : ℕ) : ExtStabState N := ⟨fun _ ↦ false, fun _ ↦ false, []⟩

lemma ExtStabState.init_def (N : ℕ) :
    ExtStabState.init N = ⟨fun _ ↦ false, fun _ ↦ false, []⟩ := by rfl
@[simp, grind =] lemma ExtStabState.init_aVec (N : ℕ) (j : Fin N) :
    (ExtStabState.init N).aVec j = false := by rfl
@[simp, grind =] lemma ExtStabState.init_bVec (N : ℕ) (j : Fin N) :
    (ExtStabState.init N).bVec j = false := by rfl
@[simp, grind =] lemma ExtStabState.init_coherent (N : ℕ) :
    (ExtStabState.init N).coherent = [] := by rfl

/-- Total unitary error operator $U_{\mathcal{E}} X^{\mathbf{a}} Z^{\mathbf{b}}$ of `st`. -/
noncomputable def ExtStabState.toLinearMap {N : ℕ} (st : ExtStabState N) : QS N →ₗ[ℂ] QS N :=
  coherentListOp st.coherent ∘ₗ (pauliXBool st.aVec).toLinearMap ∘ₗ
    (pauliZBool st.bVec).toLinearMap

lemma ExtStabState.toLinearMap_def {N : ℕ} (st : ExtStabState N) :
    st.toLinearMap = coherentListOp st.coherent ∘ₗ (pauliXBool st.aVec).toLinearMap ∘ₗ
      (pauliZBool st.bVec).toLinearMap := by rfl
@[simp, grind =] lemma ExtStabState.toLinearMap_apply {N : ℕ} (st : ExtStabState N) (ψ : QS N) :
    st.toLinearMap ψ = coherentListOp st.coherent
      ((pauliXBool st.aVec).toLinearMap ((pauliZBool st.bVec).toLinearMap ψ)) := by rfl
@[simp] lemma ExtStabState.toLinearMap_init (N : ℕ) :
    (ExtStabState.init N).toLinearMap = LinearMap.id := by
  have ha : (ExtStabState.init N).aVec = fun _ ↦ false := by rfl
  have hb : (ExtStabState.init N).bVec = fun _ ↦ false := by rfl
  rw [ExtStabState.toLinearMap_def, ExtStabState.init_coherent, coherentListOp_nil, ha, hb,
    pauliXBool_false, pauliZBool_false, map_one]; rfl

/-- Merge same-support coherent terms inside an extended stabilizer state. -/
def ExtStabState.mergeCoherent {N : ℕ} (st : ExtStabState N) : ExtStabState N :=
  ⟨st.aVec, st.bVec, mergeCoherentList st.coherent⟩

lemma ExtStabState.mergeCoherent_def {N : ℕ} (st : ExtStabState N) :
    st.mergeCoherent = ⟨st.aVec, st.bVec, mergeCoherentList st.coherent⟩ := by rfl
@[simp, grind =] lemma ExtStabState.mergeCoherent_aVec {N : ℕ} (st : ExtStabState N) :
    st.mergeCoherent.aVec = st.aVec := by rfl
@[simp, grind =] lemma ExtStabState.mergeCoherent_bVec {N : ℕ} (st : ExtStabState N) :
    st.mergeCoherent.bVec = st.bVec := by rfl
@[simp, grind =] lemma ExtStabState.mergeCoherent_coherent {N : ℕ} (st : ExtStabState N) :
    st.mergeCoherent.coherent = mergeCoherentList st.coherent := by rfl
@[simp] lemma ExtStabState.toLinearMap_mergeCoherent {N : ℕ} (st : ExtStabState N) :
    st.mergeCoherent.toLinearMap = st.toLinearMap := by
  rw [ExtStabState.toLinearMap_def, ExtStabState.toLinearMap_def, ExtStabState.mergeCoherent_def]
  simp only [coherentListOp_mergeCoherentList]

/-- Update an extended stabilizer state under a Pauli error $X^{\mathbf{x}} Z^{\mathbf{z}}$. -/
def ExtStabState.applyPauli {N : ℕ} (x z : Fin N → Bool) (st : ExtStabState N) : ExtStabState N :=
  ⟨fun j ↦ xor (st.aVec j) (x j), fun j ↦ xor (st.bVec j) (z j),
    st.coherent.map fun t ↦ ⟨zParitySign t.supp x * t.phase, t.supp⟩⟩

lemma ExtStabState.applyPauli_def {N : ℕ} (x z : Fin N → Bool) (st : ExtStabState N) :
    st.applyPauli x z = ⟨fun j ↦ xor (st.aVec j) (x j), fun j ↦ xor (st.bVec j) (z j),
      st.coherent.map fun t ↦ ⟨zParitySign t.supp x * t.phase, t.supp⟩⟩ := by rfl
@[simp, grind =] lemma ExtStabState.applyPauli_aVec {N : ℕ} (x z : Fin N → Bool)
    (st : ExtStabState N) (j : Fin N) :
    (st.applyPauli x z).aVec j = xor (st.aVec j) (x j) := by rfl
@[simp, grind =] lemma ExtStabState.applyPauli_bVec {N : ℕ} (x z : Fin N → Bool)
    (st : ExtStabState N) (j : Fin N) :
    (st.applyPauli x z).bVec j = xor (st.bVec j) (z j) := by rfl
@[simp, grind =] lemma ExtStabState.applyPauli_coherent {N : ℕ} (x z : Fin N → Bool)
    (st : ExtStabState N) : (st.applyPauli x z).coherent =
      st.coherent.map fun t ↦ ⟨zParitySign t.supp x * t.phase, t.supp⟩ := by rfl

/-- Soundness of the Pauli gate update up to global sign $\pm 1$. -/
theorem applyPauli_sound {N : ℕ} (x z : Fin N → Bool) (st : ExtStabState N) (ψ : QS N) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      ((pauliXBool x).toLinearMap ∘ₗ (pauliZBool z).toLinearMap) (st.toLinearMap ψ) =
        s • (st.applyPauli x z).toLinearMap ψ := by
  refine ⟨(zParitySign z st.aVec : ℂ), by rcases zParitySign_pm_one z st.aVec with h | h <;>
    simp [h], ?_⟩
  rw [ExtStabState.toLinearMap_def, ExtStabState.toLinearMap_def, ExtStabState.applyPauli_def]
  have hpauli : (pauliZBool z).toLinearMap ∘ₗ (pauliXBool st.aVec).toLinearMap =
      (zParitySign z st.aVec : ℂ) •
        ((pauliXBool st.aVec).toLinearMap ∘ₗ (pauliZBool z).toLinearMap) := by
    ext φ u; simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
      pauliZBool_toLinearMap_apply, pauliXBool_toLinearMap_apply, zParitySign_xor_right,
      Complex.ofReal_mul]
    have hsq : (zParitySign z st.aVec : ℂ) * (zParitySign z st.aVec : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, zParitySign_sq, Complex.ofReal_one]
    linear_combination -(φ.ofLp (fun j ↦ xor (u j) (st.aVec j)) * (zParitySign z u : ℂ)) * hsq
  have hxs : (pauliXBool x).toLinearMap ∘ₗ (pauliXBool st.aVec).toLinearMap =
      (pauliXBool fun j ↦ xor (st.aVec j) (x j)).toLinearMap := by
    rw [← Module.End.mul_eq_comp, ← map_mul, pauliXBool_mul]
    congr 2; ext j; exact Bool.xor_comm (x j) (st.aVec j)
  have hzs : (pauliZBool z).toLinearMap ∘ₗ (pauliZBool st.bVec).toLinearMap =
      (pauliZBool fun j ↦ xor (st.bVec j) (z j)).toLinearMap := by
    rw [← Module.End.mul_eq_comp, ← map_mul, pauliZBool_mul]
    congr 2; ext j; exact Bool.xor_comm (z j) (st.bVec j)
  dsimp only; simp only [LinearMap.comp_apply]
  rw [← LinearMap.comp_apply (pauliZBool z).toLinearMap, coherentListOp_comm_pauliZBool,
    LinearMap.comp_apply, ← LinearMap.comp_apply (pauliZBool z).toLinearMap, hpauli,
    LinearMap.smul_apply, LinearMap.comp_apply, map_smul, map_smul,
    ← LinearMap.comp_apply (pauliXBool x).toLinearMap, pauliXBool_comp_coherentListOp,
    LinearMap.comp_apply, ← LinearMap.comp_apply (pauliXBool x).toLinearMap, hxs,
    ← LinearMap.comp_apply (pauliZBool z).toLinearMap, hzs]

/-- Negating the angle of a coherent error preserves its $\sin^2$ collapse probability. -/
theorem sin_sq_neg (φ : ℝ) : Real.sin (-φ) ^ 2 = Real.sin φ ^ 2 := by rw [Real.sin_neg, neg_sq]

/-- Single-qubit coherent terms $\langle -2\theta, \mathbf{e}_j \rangle$ induced by a CC layer. -/
def ccLayerTerms {N : ℕ} (θ : ℝ) (aVec : Fin N → Bool) : List (CoherentTerm N) :=
  ((List.finRange N).filter fun j ↦ aVec j).map fun j ↦ ⟨-2 * θ, singleMask j⟩

lemma ccLayerTerms_def {N : ℕ} (θ : ℝ) (aVec : Fin N → Bool) : ccLayerTerms θ aVec =
    ((List.finRange N).filter fun j ↦ aVec j).map fun j ↦ ⟨-2 * θ, singleMask j⟩ := by rfl

/-- Update an extended stabilizer state after a collective coherent error layer of angle `θ`. -/
def ExtStabState.applyCCLayer {N : ℕ} (θ : ℝ) (st : ExtStabState N) : ExtStabState N :=
  ⟨st.aVec, st.bVec, st.coherent ++ ccLayerTerms θ st.aVec⟩

lemma ExtStabState.applyCCLayer_def {N : ℕ} (θ : ℝ) (st : ExtStabState N) :
    st.applyCCLayer θ = ⟨st.aVec, st.bVec, st.coherent ++ ccLayerTerms θ st.aVec⟩ := by rfl
@[simp, grind =] lemma ExtStabState.applyCCLayer_aVec {N : ℕ} (θ : ℝ) (st : ExtStabState N) :
    (st.applyCCLayer θ).aVec = st.aVec := by rfl
@[simp, grind =] lemma ExtStabState.applyCCLayer_bVec {N : ℕ} (θ : ℝ) (st : ExtStabState N) :
    (st.applyCCLayer θ).bVec = st.bVec := by rfl
@[simp, grind =] lemma ExtStabState.applyCCLayer_coherent {N : ℕ} (θ : ℝ) (st : ExtStabState N) :
    (st.applyCCLayer θ).coherent = st.coherent ++ ccLayerTerms θ st.aVec := by rfl

/-- Commuting a collective coherent error layer past $X^{\mathbf{a}}$ generates `ccLayerTerms`. -/
theorem ccErrorOp_comp_pauliXBool {N : ℕ} (θ : ℝ) (a : Fin N → Bool) :
    ccErrorOp N θ ∘ₗ (pauliXBool a).toLinearMap =
      coherentListOp (ccLayerTerms θ a) ∘ₗ (pauliXBool a).toLinearMap ∘ₗ ccErrorOp N θ := by
  ext ψ y
  have hprod : ∀ (l : List (Fin N)) (φ : QS N),
      (coherentListOp (l.map fun j ↦ ⟨-2 * θ, singleMask j⟩) φ).ofLp y = Complex.exp
        (-2 * Complex.I * (θ : ℂ) * (l.map fun j ↦ (QuantumInformation.bitSpin (y j) : ℂ)).sum) *
        φ.ofLp y := by
    intro l φ; induction l with | nil => simp | cons j rest ih =>
      simp only [List.map_cons, coherentListOp_cons, LinearMap.comp_apply,
        CoherentTerm.toLinearMap_apply, ih, List.sum_cons, ← mul_assoc, ← Complex.exp_add]
      have hz : zParitySign (singleMask j) y = QuantumInformation.bitSpin (y j) := by
        rw [zParitySign_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have h1 : (∏ k ∈ Finset.univ.erase j,
            if singleMask j k then QuantumInformation.bitSpin (y k) else 1) = 1 :=
          Finset.prod_eq_one fun k hk ↦ by rw [singleMask_ne (Finset.ne_of_mem_erase hk)]; rfl
        rw [h1, mul_one, singleMask_self]; rfl
      rw [hz]; congr 2; push_cast; ring
  have hsum : (((List.finRange N).filter fun j ↦ a j).map
        fun j ↦ (QuantumInformation.bitSpin (y j) : ℂ)).sum =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a j), (QuantumInformation.bitSpin (y j) : ℂ) := by
    rw [← List.sum_toFinset _ ((List.nodup_finRange N).filter _)]; congr 1; ext j; simp
  have hdiff : (∑ j : Fin N, (QuantumInformation.bitSpin (xor (y j) (a j)) : ℂ)) =
      (∑ j : Fin N, (QuantumInformation.bitSpin (y j) : ℂ)) -
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ a j),
          (QuantumInformation.bitSpin (y j) : ℂ) := by
    rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases a j <;> simp [QuantumInformation.bitSpin_not]; ring
  simp only [LinearMap.comp_apply, ccErrorOp_def, QuantumInformation.diagPhaseUnitary_apply,
    pauliXBool_toLinearMap_apply, ccLayerTerms_def, hprod, hsum, ← mul_assoc, ← Complex.exp_add]
  push_cast at hdiff ⊢; rw [hdiff]; congr 2; ring

/-- Soundness of the collective coherent error layer update on any $w$-CE ideal state. -/
theorem applyCCLayer_sound {N w : ℕ} (θ : ℝ) (st : ExtStabState N)
    {ψ : QS N} (hψ : ψ ∈ QuantumInformation.fixedWeightSubspace N w) :
    ccErrorOp N θ (st.toLinearMap ψ) =
      Complex.exp (-Complex.I * θ * ((N : ℤ) - 2 * (w : ℤ))) •
        (st.applyCCLayer θ).toLinearMap ψ := by
  have hce := ccErrorOp_eq_smul_of_mem_fixedWeightSubspace θ hψ
  have hz : ccErrorOp N θ ((pauliZBool st.bVec).toLinearMap ψ) =
      (pauliZBool st.bVec).toLinearMap (ccErrorOp N θ ψ) := by
    ext y; simp only [ccErrorOp_def, QuantumInformation.diagPhaseUnitary_apply,
      pauliZBool_toLinearMap_apply]; ring
  rw [ExtStabState.toLinearMap_def, ExtStabState.toLinearMap_def, ExtStabState.applyCCLayer_def]
  dsimp only; simp only [LinearMap.comp_apply, coherentListOp_append]
  rw [← LinearMap.comp_apply (ccErrorOp N θ), coherentListOp_comm_ccErrorOp,
    LinearMap.comp_apply, ← LinearMap.comp_apply (ccErrorOp N θ), ccErrorOp_comp_pauliXBool,
    LinearMap.comp_apply, LinearMap.comp_apply, hz, hce, map_smul, map_smul, map_smul, map_smul]

/-- Two-qubit Clifford gate operations supported by the extended stabilizer simulator. -/
inductive TwoQubitGate (N : ℕ) where
  /-- Controlled-NOT gate $CX_{\mathrm{ctrl},\mathrm{tgt}}$ with distinct qubits. -/
  | cx (ctrl tgt : Fin N) (h : ctrl ≠ tgt) : TwoQubitGate N
  /-- Zero-controlled-NOT gate $C_0 X_{\mathrm{ctrl},\mathrm{tgt}}$ with distinct qubits. -/
  | c0x (ctrl tgt : Fin N) (h : ctrl ≠ tgt) : TwoQubitGate N
  /-- Controlled-$Z$ gate $CZ_{\mathrm{ctrl},\mathrm{tgt}}$ with distinct qubits. -/
  | cz (ctrl tgt : Fin N) (h : ctrl ≠ tgt) : TwoQubitGate N
  /-- Zero-controlled-$Z$ gate $C_0 Z_{\mathrm{ctrl},\mathrm{tgt}}$ with distinct qubits. -/
  | c0z (ctrl tgt : Fin N) (h : ctrl ≠ tgt) : TwoQubitGate N

/-- Ideal unitary linear operator on `QubitSpace N` for a `TwoQubitGate N`. -/
noncomputable def TwoQubitGate.toLinearMap {N : ℕ} : TwoQubitGate N → (QS N →ₗ[ℂ] QS N)
  | .cx ctrl tgt _ => cnotOp ctrl tgt
  | .c0x ctrl tgt _ => c0notOp ctrl tgt
  | .cz ctrl tgt _ => czOp ctrl tgt
  | .c0z ctrl tgt _ => c0zOp ctrl tgt

@[simp, grind =] lemma TwoQubitGate.toLinearMap_cx {N : ℕ} (ctrl tgt : Fin N) (h : ctrl ≠ tgt) :
    (TwoQubitGate.cx ctrl tgt h).toLinearMap = cnotOp ctrl tgt := by rfl
@[simp, grind =] lemma TwoQubitGate.toLinearMap_c0x {N : ℕ} (ctrl tgt : Fin N) (h : ctrl ≠ tgt) :
    (TwoQubitGate.c0x ctrl tgt h).toLinearMap = c0notOp ctrl tgt := by rfl
@[simp, grind =] lemma TwoQubitGate.toLinearMap_cz {N : ℕ} (ctrl tgt : Fin N) (h : ctrl ≠ tgt) :
    (TwoQubitGate.cz ctrl tgt h).toLinearMap = czOp ctrl tgt := by rfl
@[simp, grind =] lemma TwoQubitGate.toLinearMap_c0z {N : ℕ} (ctrl tgt : Fin N) (h : ctrl ≠ tgt) :
    (TwoQubitGate.c0z ctrl tgt h).toLinearMap = c0zOp ctrl tgt := by rfl

/-- Standard stabilizer Pauli-frame update `(a', b')` under conjugation by a `TwoQubitGate N`. -/
def updatePauliTwoQubit {N : ℕ} :
    TwoQubitGate N → (Fin N → Bool) → (Fin N → Bool) → (Fin N → Bool) × (Fin N → Bool)
  | .cx ctrl tgt _, a, b | .c0x ctrl tgt _, a, b =>
    (if a ctrl then Function.update a tgt (!a tgt) else a,
     if b tgt then Function.update b ctrl (!b ctrl) else b)
  | .cz ctrl tgt _, a, b | .c0z ctrl tgt _, a, b => (a, fun j ↦
      if j = ctrl then xor (b j) (a tgt) else if j = tgt then xor (b j) (a ctrl) else b j)

@[simp, grind =] lemma updatePauliTwoQubit_cx {N : ℕ} (ctrl tgt : Fin N) (h : ctrl ≠ tgt)
    (a b : Fin N → Bool) : updatePauliTwoQubit (.cx ctrl tgt h) a b =
      (if a ctrl then Function.update a tgt (!a tgt) else a,
       if b tgt then Function.update b ctrl (!b ctrl) else b) := by rfl
@[simp, grind =] lemma updatePauliTwoQubit_c0x {N : ℕ} (ctrl tgt : Fin N) (h : ctrl ≠ tgt)
    (a b : Fin N → Bool) : updatePauliTwoQubit (.c0x ctrl tgt h) a b =
      (if a ctrl then Function.update a tgt (!a tgt) else a,
       if b tgt then Function.update b ctrl (!b ctrl) else b) := by rfl
@[simp, grind =] lemma updatePauliTwoQubit_cz {N : ℕ} (ctrl tgt : Fin N) (h : ctrl ≠ tgt)
    (a b : Fin N → Bool) : updatePauliTwoQubit (.cz ctrl tgt h) a b = (a, fun j ↦
      if j = ctrl then xor (b j) (a tgt) else if j = tgt then xor (b j) (a ctrl) else b j) := by
  rfl
@[simp, grind =] lemma updatePauliTwoQubit_c0z {N : ℕ} (ctrl tgt : Fin N) (h : ctrl ≠ tgt)
    (a b : Fin N → Bool) : updatePauliTwoQubit (.c0z ctrl tgt h) a b = (a, fun j ↦
      if j = ctrl then xor (b j) (a tgt) else if j = tgt then xor (b j) (a ctrl) else b j) := by
  rfl

/-- Repaired coherent-term propagation rule for a `TwoQubitGate N`. -/
def updateCoherentTerm {N : ℕ} : TwoQubitGate N → CoherentTerm N → CoherentTerm N
  | .cx ctrl tgt _, t =>
    if t.supp tgt then ⟨t.phase, Function.update t.supp ctrl (!t.supp ctrl)⟩ else t
  | .c0x ctrl tgt _, t =>
    if t.supp tgt then ⟨-t.phase, Function.update t.supp ctrl (!t.supp ctrl)⟩ else t
  | .cz _ _ _, t | .c0z _ _ _, t => t

@[simp, grind =] lemma updateCoherentTerm_cx {N : ℕ} (ctrl tgt : Fin N) (h : ctrl ≠ tgt)
    (t : CoherentTerm N) : updateCoherentTerm (.cx ctrl tgt h) t =
      if t.supp tgt then ⟨t.phase, Function.update t.supp ctrl (!t.supp ctrl)⟩ else t := by rfl
@[simp, grind =] lemma updateCoherentTerm_c0x {N : ℕ} (ctrl tgt : Fin N) (h : ctrl ≠ tgt)
    (t : CoherentTerm N) : updateCoherentTerm (.c0x ctrl tgt h) t =
      if t.supp tgt then ⟨-t.phase, Function.update t.supp ctrl (!t.supp ctrl)⟩ else t := by rfl
@[simp, grind =] lemma updateCoherentTerm_cz {N : ℕ} (ctrl tgt : Fin N) (h : ctrl ≠ tgt)
    (t : CoherentTerm N) : updateCoherentTerm (.cz ctrl tgt h) t = t := by rfl
@[simp, grind =] lemma updateCoherentTerm_c0z {N : ℕ} (ctrl tgt : Fin N) (h : ctrl ≠ tgt)
    (t : CoherentTerm N) : updateCoherentTerm (.c0z ctrl tgt h) t = t := by rfl

/-- Extended stabilizer state update under a two-qubit Clifford gate `G : TwoQubitGate N`. -/
def ExtStabState.applyTwoQubitGate {N : ℕ} (G : TwoQubitGate N) (st : ExtStabState N) :
    ExtStabState N :=
  let ab := updatePauliTwoQubit G st.aVec st.bVec
  ⟨ab.1, ab.2, st.coherent.map (updateCoherentTerm G)⟩

lemma ExtStabState.applyTwoQubitGate_def {N : ℕ} (G : TwoQubitGate N) (st : ExtStabState N) :
    st.applyTwoQubitGate G = ⟨(updatePauliTwoQubit G st.aVec st.bVec).1,
      (updatePauliTwoQubit G st.aVec st.bVec).2, st.coherent.map (updateCoherentTerm G)⟩ := by rfl
@[simp, grind =] lemma ExtStabState.applyTwoQubitGate_aVec {N : ℕ} (G : TwoQubitGate N)
    (st : ExtStabState N) :
    (st.applyTwoQubitGate G).aVec = (updatePauliTwoQubit G st.aVec st.bVec).1 := by rfl
@[simp, grind =] lemma ExtStabState.applyTwoQubitGate_bVec {N : ℕ} (G : TwoQubitGate N)
    (st : ExtStabState N) :
    (st.applyTwoQubitGate G).bVec = (updatePauliTwoQubit G st.aVec st.bVec).2 := by rfl
@[simp, grind =] lemma ExtStabState.applyTwoQubitGate_coherent {N : ℕ} (G : TwoQubitGate N)
    (st : ExtStabState N) :
    (st.applyTwoQubitGate G).coherent = st.coherent.map (updateCoherentTerm G) := by rfl

private lemma twoQubitGate_comp_coherentListOp {N : ℕ} (G : TwoQubitGate N)
    (es : List (CoherentTerm N)) : G.toLinearMap ∘ₗ coherentListOp es =
      coherentListOp (es.map (updateCoherentTerm G)) ∘ₗ G.toLinearMap := by
  have hterm : ∀ t : CoherentTerm N,
      G.toLinearMap ∘ₗ t.toLinearMap = (updateCoherentTerm G t).toLinearMap ∘ₗ G.toLinearMap := by
    intro t; cases G with
    | cx ctrl tgt h =>
      simp only [TwoQubitGate.toLinearMap, updateCoherentTerm, CoherentTerm.toLinearMap_def]
      rw [cnotOp_comp_multiZRot h]; cases t.supp tgt <;> simp
    | c0x ctrl tgt h =>
      simp only [TwoQubitGate.toLinearMap, updateCoherentTerm, CoherentTerm.toLinearMap_def]
      rw [c0notOp_comp_multiZRot h]; cases t.supp tgt <;> simp
    | cz ctrl tgt _ => exact czOp_comp_multiZRot ctrl tgt t.supp t.phase
    | c0z ctrl tgt _ => exact c0zOp_comp_multiZRot ctrl tgt t.supp t.phase
  induction es with | nil => simp | cons t rest ih =>
    rw [coherentListOp_cons, List.map_cons, coherentListOp_cons, ← LinearMap.comp_assoc,
      hterm, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

private lemma pauliX_comp_pauliXBool_pauliZBool {N : ℕ} (j : Fin N) (a b : Fin N → Bool) :
    (pauliX j).toLinearMap ∘ₗ (pauliXBool a).toLinearMap ∘ₗ (pauliZBool b).toLinearMap =
      (if b j then (-1 : ℂ) else 1) • ((pauliXBool a).toLinearMap ∘ₗ
        (pauliZBool b).toLinearMap ∘ₗ (pauliX j).toLinearMap) := by
  ext ψ y; simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    pauliX_toLinearMap, QuantumInformation.pauliXOp_apply, pauliXBool_toLinearMap_apply,
    pauliZBool_toLinearMap_apply]
  have hf : (fun k : Fin N ↦ xor (QuantumInformation.bitFlip j y k) (a k)) =
      QuantumInformation.bitFlip j (fun k ↦ xor (y k) (a k)) := by
    ext k; by_cases hk : k = j
    · subst hk; simp [QuantumInformation.bitFlip_same]
    · simp [QuantumInformation.bitFlip_ne y hk, QuantumInformation.bitFlip_ne _ hk]
  rw [hf, zParitySign_bitFlip_local]; cases b j <;> simp

private lemma pauliZ_comp_pauliXBool_pauliZBool {N : ℕ} (j : Fin N) (a b : Fin N → Bool) :
    (pauliZ j).toLinearMap ∘ₗ (pauliXBool a).toLinearMap ∘ₗ (pauliZBool b).toLinearMap =
      (if a j then (-1 : ℂ) else 1) • ((pauliXBool a).toLinearMap ∘ₗ
        (pauliZBool b).toLinearMap ∘ₗ (pauliZ j).toLinearMap) := by
  ext ψ y; simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    pauliZ_toLinearMap, QuantumInformation.pauliZOp_apply, pauliXBool_toLinearMap_apply,
    pauliZBool_toLinearMap_apply]
  have hs : (QuantumInformation.bitSpin (y j) : ℂ) =
      (if a j then (-1 : ℂ) else 1) * (QuantumInformation.bitSpin (xor (y j) (a j)) : ℂ) := by
    cases y j <;> cases a j <;> simp
  rw [hs]; ring

private lemma zParitySign_czMask {N : ℕ} {ctrl tgt : Fin N} (h : ctrl ≠ tgt)
    (b a u : Fin N → Bool) :
    zParitySign (fun j ↦ if j = ctrl then xor (b j) (a tgt)
          else if j = tgt then xor (b j) (a ctrl) else b j) u =
      zParitySign b u * ((if a tgt then QuantumInformation.bitSpin (u ctrl) else 1) *
        (if a ctrl then QuantumInformation.bitSpin (u tgt) else 1)) := by
  let d : Fin N → Bool := fun j ↦ if j = ctrl then a tgt else if j = tgt then a ctrl else false
  have hxor : (fun j ↦ if j = ctrl then xor (b j) (a tgt)
        else if j = tgt then xor (b j) (a ctrl) else b j) = fun j ↦ xor (b j) (d j) := by
    ext j; by_cases hc : j = ctrl
    · subst hc; simp [d]
    · by_cases ht : j = tgt <;> simp [d, hc, ht, h.symm]
  rw [hxor, zParitySign_xor_left]; congr 1
  rw [zParitySign_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ctrl),
    ← Finset.mul_prod_erase (Finset.univ.erase ctrl) _
      (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ tgt⟩)]
  have hrest : (∏ k ∈ (Finset.univ.erase ctrl).erase tgt,
      if d k then QuantumInformation.bitSpin (u k) else 1) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      simp [d, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk), Finset.ne_of_mem_erase hk]
  simp only [d, ↓reduceIte, h.symm, hrest, mul_one]

private lemma twoQubitGate_comp_pauli {N : ℕ} (G : TwoQubitGate N) (a b : Fin N → Bool) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      G.toLinearMap ∘ₗ (pauliXBool a).toLinearMap ∘ₗ (pauliZBool b).toLinearMap =
        s • ((pauliXBool (updatePauliTwoQubit G a b).1).toLinearMap ∘ₗ
          (pauliZBool (updatePauliTwoQubit G a b).2).toLinearMap ∘ₗ G.toLinearMap) := by
  have hcx : ∀ {ctrl tgt : Fin N} (h : ctrl ≠ tgt),
      cnotOp ctrl tgt ∘ₗ (pauliXBool a).toLinearMap ∘ₗ (pauliZBool b).toLinearMap =
        (pauliXBool (if a ctrl then Function.update a tgt (!a tgt) else a)).toLinearMap ∘ₗ
          (pauliZBool (if b tgt then Function.update b ctrl (!b ctrl) else b)).toLinearMap ∘ₗ
          cnotOp ctrl tgt := by
    intro ctrl tgt h; ext ψ y; simp only [LinearMap.comp_apply, cnotOp_apply,
      pauliXBool_toLinearMap_apply, pauliZBool_toLinearMap_apply]
    have hbit : (fun j ↦ xor (cnotPerm ctrl tgt y j) (a j)) = cnotPerm ctrl tgt
        (fun j ↦ xor (y j) ((if a ctrl then Function.update a tgt (!a tgt) else a) j)) := by
      ext j; by_cases hj : j = tgt
      · subst hj; simp only [cnotPerm_apply, h, ↓reduceIte, QuantumInformation.bitFlip_same]
        cases hac : a ctrl <;> cases hyc : y ctrl <;> cases hyj : y j <;> cases haj : a j <;>
          simp [hac, haj, Function.update_of_ne h]
      · simp only [cnotPerm_apply, h, ↓reduceIte]; cases hyc : y ctrl <;> cases hac : a ctrl <;>
          simp [hac, QuantumInformation.bitFlip_ne _ hj, Function.update_of_ne hj,
            Function.update_of_ne h]
    rw [hbit, zParitySign_cnotPerm_local h]
  have hcz : ∀ {ctrl tgt : Fin N} (h : ctrl ≠ tgt),
      czOp ctrl tgt ∘ₗ (pauliXBool a).toLinearMap ∘ₗ (pauliZBool b).toLinearMap =
        (if a ctrl && a tgt then (-1 : ℂ) else 1) •
          ((pauliXBool a).toLinearMap ∘ₗ (pauliZBool fun j ↦ if j = ctrl then xor (b j) (a tgt)
            else if j = tgt then xor (b j) (a ctrl) else b j).toLinearMap ∘ₗ czOp ctrl tgt) := by
    intro ctrl tgt h; ext ψ y; simp only [LinearMap.comp_apply, LinearMap.smul_apply,
      PiLp.smul_apply, smul_eq_mul, czOp_apply, pauliXBool_toLinearMap_apply,
      pauliZBool_toLinearMap_apply, zParitySign_czMask h, Complex.ofReal_mul]
    have hsign : (if y ctrl && y tgt then (-1 : ℂ) else 1) =
        (if a ctrl && a tgt then (-1 : ℂ) else 1) *
        (((if a tgt then (QuantumInformation.bitSpin (xor (y ctrl) (a ctrl)) : ℂ) else 1) *
          (if a ctrl then (QuantumInformation.bitSpin (xor (y tgt) (a tgt)) : ℂ) else 1)) *
          (if xor (y ctrl) (a ctrl) && xor (y tgt) (a tgt) then (-1 : ℂ) else 1)) := by
      cases y ctrl <;> cases y tgt <;> cases a ctrl <;> cases a tgt <;> simp
    have hc : ∀ (p : Bool) (r : ℝ), ((if p then r else 1 : ℝ) : ℂ) = if p then (r : ℂ) else 1 :=
      fun p r ↦ by cases p <;> simp
    rw [hc, hc, hsign]; ring
  cases G with
  | cx ctrl tgt h => exact ⟨1, Or.inl rfl, by rw [one_smul]; exact hcx h⟩
  | c0x ctrl tgt h =>
    refine ⟨if b tgt then (-1 : ℂ) else 1, by cases b tgt <;> simp, ?_⟩
    simp only [TwoQubitGate.toLinearMap, updatePauliTwoQubit]
    have hbt : (if b tgt then Function.update b ctrl (!b ctrl) else b) tgt = b tgt := by
      by_cases hb : b tgt <;> simp [hb, Function.update_of_ne h.symm]
    have h1 := congrArg (fun T ↦ T ∘ₗ cnotOp ctrl tgt) (pauliX_comp_pauliXBool_pauliZBool tgt
      (if a ctrl then Function.update a tgt (!a tgt) else a)
      (if b tgt then Function.update b ctrl (!b ctrl) else b))
    simp only [LinearMap.comp_assoc, LinearMap.smul_comp, hbt] at h1
    rw [c0notOp_eq_pauliX_comp_cnotOp h, LinearMap.comp_assoc, hcx h]
    simpa only [LinearMap.comp_assoc, LinearMap.comp_smul] using h1
  | cz ctrl tgt h =>
    exact ⟨if a ctrl && a tgt then (-1 : ℂ) else 1, by cases a ctrl <;> cases a tgt <;> simp,
      hcz h⟩
  | c0z ctrl tgt h =>
    refine ⟨if (!a ctrl) && a tgt then (-1 : ℂ) else 1, by cases a ctrl <;> cases a tgt <;> simp,
      ?_⟩
    simp only [TwoQubitGate.toLinearMap, updatePauliTwoQubit]
    let b' : Fin N → Bool := fun j ↦
      if j = ctrl then xor (b j) (a tgt) else if j = tgt then xor (b j) (a ctrl) else b j
    have h1 := congrArg (fun T ↦ T ∘ₗ czOp ctrl tgt) (pauliZ_comp_pauliXBool_pauliZBool tgt a b')
    simp only [LinearMap.comp_assoc, LinearMap.smul_comp] at h1
    have hs : (if a ctrl && a tgt then (-1 : ℂ) else 1) * (if a tgt then (-1 : ℂ) else 1) =
        if (!a ctrl) && a tgt then (-1 : ℂ) else 1 := by cases a ctrl <;> cases a tgt <;> simp
    rw [c0zOp_eq_pauliZ_comp_czOp, LinearMap.comp_assoc, hcz h, LinearMap.comp_smul]
    change (if a ctrl && a tgt then (-1 : ℂ) else 1) • ((pauliZ tgt).toLinearMap ∘ₗ
      (pauliXBool a).toLinearMap ∘ₗ (pauliZBool b').toLinearMap ∘ₗ czOp ctrl tgt) = _
    rw [h1, smul_smul, hs]

/-- Exact conjugation soundness for two-qubit Clifford gates $\{CX, C_0X, CZ, C_0Z\}$ up to sign
$\pm 1$. -/
theorem applyTwoQubitGate_sound {N : ℕ} (G : TwoQubitGate N) (st : ExtStabState N) (ψ : QS N) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      G.toLinearMap (st.toLinearMap ψ) =
        s • (st.applyTwoQubitGate G).toLinearMap (G.toLinearMap ψ) := by
  obtain ⟨s, hs, hpauli⟩ := twoQubitGate_comp_pauli G st.aVec st.bVec
  refine ⟨s, hs, ?_⟩; rw [ExtStabState.toLinearMap_def, ExtStabState.toLinearMap_def,
    ExtStabState.applyTwoQubitGate_def]; dsimp only; simp only [LinearMap.comp_apply]
  rw [← LinearMap.comp_apply G.toLinearMap, twoQubitGate_comp_coherentListOp,
    LinearMap.comp_apply, ← LinearMap.comp_apply G.toLinearMap]
  have hpa := DFunLike.congr_fun hpauli ψ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hpa ⊢; rw [hpa, map_smul]

/-- Single-qubit $X$-basis orthogonal projector
$\Pi_X(\mathrm{anc}, m) = \frac{1}{2}(I + (-1)^m X_{\mathrm{anc}})$. -/
noncomputable def xBasisProj {N : ℕ} (anc : Fin N) (m : Bool) : QS N →ₗ[ℂ] QS N :=
  ((2 : ℂ)⁻¹) • (LinearMap.id + (if m then (-1 : ℂ) else 1) • (pauliX anc).toLinearMap)

lemma xBasisProj_def {N : ℕ} (anc : Fin N) (m : Bool) : xBasisProj anc m =
    ((2 : ℂ)⁻¹) • (LinearMap.id + (if m then (-1 : ℂ) else 1) • (pauliX anc).toLinearMap) :=
  by rfl
@[simp, grind =] lemma xBasisProj_apply {N : ℕ} (anc : Fin N) (m : Bool) (ψ : QS N) :
    xBasisProj anc m ψ =
      ((2 : ℂ)⁻¹) • (ψ + (if m then (-1 : ℂ) else 1) • (pauliX anc).toLinearMap ψ) := by rfl

private lemma pauliX_comp_pauliX {N : ℕ} (anc : Fin N) :
    (pauliX anc).toLinearMap ∘ₗ (pauliX anc).toLinearMap = LinearMap.id := by
  have h1 : pauliX anc * pauliX anc = 1 := by ext <;> simp
  rw [← Module.End.mul_eq_comp, ← map_mul, h1, map_one]; rfl

/-- Each $X$-basis measurement projector `xBasisProj anc m` is idempotent. -/
@[simp] theorem xBasisProj_comp_self {N : ℕ} (anc : Fin N) (m : Bool) :
    xBasisProj anc m ∘ₗ xBasisProj anc m = xBasisProj anc m := by
  ext ψ y; have hXX : (pauliX anc).toLinearMap ((pauliX anc).toLinearMap ψ) = ψ :=
    DFunLike.congr_fun (pauliX_comp_pauliX anc) ψ
  simp only [LinearMap.comp_apply, xBasisProj_apply, map_smul, map_add, hXX, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul]; cases m <;> simp <;> ring

/-- Opposite $X$-basis measurement projectors are mutually orthogonal. -/
theorem xBasisProj_comp_not {N : ℕ} (anc : Fin N) (m : Bool) :
    xBasisProj anc m ∘ₗ xBasisProj anc (!m) = 0 := by
  ext ψ y; have hXX : (pauliX anc).toLinearMap ((pauliX anc).toLinearMap ψ) = ψ :=
    DFunLike.congr_fun (pauliX_comp_pauliX anc) ψ
  simp only [LinearMap.comp_apply, xBasisProj_apply, map_smul, map_add, hXX, LinearMap.zero_apply,
    PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul]; cases m <;> simp <;> ring

/-- The two $X$-basis measurement projectors sum to the identity operator. -/
theorem xBasisProj_add_not {N : ℕ} (anc : Fin N) :
    xBasisProj anc false + xBasisProj anc true = LinearMap.id := by
  ext ψ y; simp only [xBasisProj_apply, Bool.false_eq_true, ↓reduceIte, one_smul,
    LinearMap.add_apply, LinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Each $X$-basis measurement projector is Hermitian (self-adjoint). -/
theorem inner_xBasisProj {N : ℕ} (anc : Fin N) (m : Bool) (ψ φ : QS N) :
    ⟪xBasisProj anc m ψ, φ⟫_ℂ = ⟪ψ, xBasisProj anc m φ⟫_ℂ := by
  have hX : ⟪(pauliX anc).toLinearMap ψ, φ⟫_ℂ = ⟪ψ, (pauliX anc).toLinearMap φ⟫_ℂ := by
    rw [← (pauliX anc).inner_toLinearMap ((pauliX anc).toLinearMap ψ) φ,
      ← LinearMap.comp_apply, pauliX_comp_pauliX, LinearMap.id_apply]
  rw [xBasisProj_apply, xBasisProj_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, hX]; cases m <;> simp [map_ofNat]

/-- `xBasisProj anc m` projects onto the $(-1)^m$ eigenspace of $X_{\mathrm{anc}}$. -/
theorem pauliX_comp_xBasisProj {N : ℕ} (anc : Fin N) (m : Bool) :
    (pauliX anc).toLinearMap ∘ₗ xBasisProj anc m =
      (if m then (-1 : ℂ) else 1) • xBasisProj anc m := by
  rw [xBasisProj_def, LinearMap.comp_smul, LinearMap.comp_add, LinearMap.comp_id,
    LinearMap.comp_smul, pauliX_comp_pauliX]; ext ψ y
  cases m <;> simp only [Bool.false_eq_true, ↓reduceIte, one_smul, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.id_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] <;>
    ring

/-- Any coherent error list disjoint from `anc` commutes with `xBasisProj anc m`. -/
theorem xBasisProj_coherentListOp_comm {N : ℕ} (anc : Fin N) (m : Bool)
    (es : List (CoherentTerm N)) (hes : ∀ t ∈ es, t.supp anc = false) :
    xBasisProj anc m ∘ₗ coherentListOp es = coherentListOp es ∘ₗ xBasisProj anc m := by
  have hX : (pauliX anc).toLinearMap ∘ₗ coherentListOp es =
      coherentListOp es ∘ₗ (pauliX anc).toLinearMap := by
    induction es with | nil => simp | cons t rest ih =>
      have ht := hes t List.mem_cons_self
      have hr : ∀ s ∈ rest, s.supp anc = false := fun s hs ↦ hes s (List.mem_cons_of_mem t hs)
      rw [coherentListOp_cons, ← LinearMap.comp_assoc, CoherentTerm.toLinearMap_def,
        pauliX_comp_multiZRot]; simp only [ht, Bool.false_eq_true, ↓reduceIte]
      rw [LinearMap.comp_assoc, ih hr, ← LinearMap.comp_assoc]
  rw [xBasisProj_def, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.add_comp,
    LinearMap.comp_add, LinearMap.id_comp, LinearMap.comp_id, LinearMap.smul_comp,
    LinearMap.comp_smul, hX]

private lemma pauliZBool_pairMask_eq {N : ℕ} (data anc : Fin N) :
    pauliZBool (pairMask data anc) = pauliZ data * pauliZ anc := by ext <;> simp [pauliZBool_def]

private lemma pauliX_pauliZ_pair_comm {N : ℕ} {data anc : Fin N} (h : data ≠ anc) :
    (pauliX anc).toLinearMap ∘ₗ (pauliZ data).toLinearMap ∘ₗ (pauliZ anc).toLinearMap =
      (-1 : ℂ) • ((pauliZ data).toLinearMap ∘ₗ (pauliZ anc).toLinearMap ∘ₗ
        (pauliX anc).toLinearMap) := by
  ext ψ y; simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    pauliX_toLinearMap, pauliZ_toLinearMap, QuantumInformation.pauliXOp_apply,
    QuantumInformation.pauliZOp_apply, QuantumInformation.bitFlip_ne y h,
    QuantumInformation.bitFlip_same, QuantumInformation.bitSpin_not]; push_cast; ring

private lemma xBasisProj_branch_aux {N : ℕ} {data anc : Fin N} (h : data ≠ anc)
    (aVec bVec : Fin N → Bool) {ψ : QS N} (hanc : (pauliX anc).toLinearMap ψ = ψ) :
    let Φ := (pauliXBool aVec).toLinearMap ((pauliZBool bVec).toLinearMap ψ)
    let Φ₁ := (pauliZ data).toLinearMap ((pauliZ anc).toLinearMap Φ)
    xBasisProj anc (bVec anc) Φ = Φ ∧ xBasisProj anc (!bVec anc) Φ = 0 ∧
      xBasisProj anc (bVec anc) Φ₁ = 0 ∧ xBasisProj anc (!bVec anc) Φ₁ = Φ₁ := by
  intro Φ Φ₁
  have hXΦ : (pauliX anc).toLinearMap Φ = (if bVec anc then (-1 : ℂ) else 1) • Φ := by
    have hc := DFunLike.congr_fun (pauliX_comp_pauliXBool_pauliZBool anc aVec bVec) ψ
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, hanc] using hc
  have hXΦ₁ : (pauliX anc).toLinearMap Φ₁ = (-(if bVec anc then (-1 : ℂ) else 1)) • Φ₁ := by
    have hc := DFunLike.congr_fun (pauliX_pauliZ_pair_comm h) Φ
    change (pauliX anc).toLinearMap Φ₁ = _ at hc
    rw [hc]; simp only [LinearMap.comp_apply, LinearMap.smul_apply, hXΦ, map_smul, smul_smul]
    cases bVec anc <;> simp <;> rfl
  have hpair : ∀ (v : QS N) (b : Bool),
      (pauliX anc).toLinearMap v = (if b then (-1 : ℂ) else 1) • v →
      xBasisProj anc b v = v ∧ xBasisProj anc (!b) v = 0 := by
    intro v b hv; refine ⟨?_, ?_⟩ <;> ext y <;> simp only [xBasisProj_apply, hv, PiLp.smul_apply,
      PiLp.add_apply, PiLp.zero_apply, smul_eq_mul] <;> cases b <;> simp <;> ring
  have h1 := hpair Φ (bVec anc) hXΦ
  have h2 := hpair Φ₁ (!bVec anc) (by rw [hXΦ₁]; cases bVec anc <;> simp)
  exact ⟨h1.1, h1.2, by simpa using h2.2, h2.1⟩

/-- Unflipped $X$-basis ancilla measurement branch ($m_a = b_a$). -/
theorem xBasisProj_measure_same {N : ℕ} {data anc : Fin N} (h : data ≠ anc) (θ : ℝ)
    (aVec bVec : Fin N → Bool) {ψ : QS N} (hanc : (pauliX anc).toLinearMap ψ = ψ) :
    xBasisProj anc (bVec anc) (multiZRot (pairMask data anc) θ
        ((pauliXBool aVec).toLinearMap ((pauliZBool bVec).toLinearMap ψ))) =
      (Real.cos θ : ℂ) • ((pauliXBool aVec).toLinearMap ((pauliZBool bVec).toLinearMap ψ)) := by
  have ⟨hs0, _, hs1, _⟩ := xBasisProj_branch_aux h aVec bVec hanc
  rw [multiZRot_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, pauliZBool_pairMask_eq, map_mul, Module.End.mul_eq_comp,
    LinearMap.comp_apply, map_add, map_smul, map_smul, hs0, hs1, smul_zero, add_zero]

/-- Born probability $\cos^2(\theta)$ for the unflipped $X$-basis ancilla measurement branch. -/
theorem norm_sq_xBasisProj_measure_same {N : ℕ} {data anc : Fin N} (h : data ≠ anc) (θ : ℝ)
    (aVec bVec : Fin N → Bool) {ψ : QS N} (hanc : (pauliX anc).toLinearMap ψ = ψ)
    (hnorm : QuantumInformation.IsNormalizedState ψ) :
    ‖xBasisProj anc (bVec anc) (multiZRot (pairMask data anc) θ
        ((pauliXBool aVec).toLinearMap ((pauliZBool bVec).toLinearMap ψ)))‖ ^ 2 =
      Real.cos θ ^ 2 := by
  rw [xBasisProj_measure_same h θ aVec bVec hanc, norm_smul, PauliOp.norm_toLinearMap,
    PauliOp.norm_toLinearMap, (QuantumInformation.isNormalizedState_iff ψ).mp hnorm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Flipped $X$-basis ancilla measurement branch ($m_a = b_a \oplus 1$) inducing
$Z_{\mathrm{data}} Z_{\mathrm{anc}}$. -/
theorem xBasisProj_measure_flip {N : ℕ} {data anc : Fin N} (h : data ≠ anc) (θ : ℝ)
    (aVec bVec : Fin N → Bool) {ψ : QS N} (hanc : (pauliX anc).toLinearMap ψ = ψ) :
    xBasisProj anc (!bVec anc) (multiZRot (pairMask data anc) θ
        ((pauliXBool aVec).toLinearMap ((pauliZBool bVec).toLinearMap ψ))) =
      (Complex.I * Real.sin θ) • ((pauliZ data).toLinearMap ((pauliZ anc).toLinearMap
        ((pauliXBool aVec).toLinearMap ((pauliZBool bVec).toLinearMap ψ)))) := by
  have ⟨_, hf0, _, hf1⟩ := xBasisProj_branch_aux h aVec bVec hanc
  rw [multiZRot_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, pauliZBool_pairMask_eq, map_mul, Module.End.mul_eq_comp,
    LinearMap.comp_apply, map_add, map_smul, map_smul, hf0, hf1, smul_zero, zero_add]

/-- Born probability $\sin^2(\theta)$ for the flipped $X$-basis ancilla measurement branch. -/
theorem norm_sq_xBasisProj_measure_flip {N : ℕ} {data anc : Fin N} (h : data ≠ anc) (θ : ℝ)
    (aVec bVec : Fin N → Bool) {ψ : QS N} (hanc : (pauliX anc).toLinearMap ψ = ψ)
    (hnorm : QuantumInformation.IsNormalizedState ψ) :
    ‖xBasisProj anc (!bVec anc) (multiZRot (pairMask data anc) θ
        ((pauliXBool aVec).toLinearMap ((pauliZBool bVec).toLinearMap ψ)))‖ ^ 2 =
      Real.sin θ ^ 2 := by
  rw [xBasisProj_measure_flip h θ aVec bVec hanc, norm_smul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, PauliOp.norm_toLinearMap, PauliOp.norm_toLinearMap,
    PauliOp.norm_toLinearMap, PauliOp.norm_toLinearMap,
    (QuantumInformation.isNormalizedState_iff ψ).mp hnorm, mul_one, sq_abs]

/-- The two $X$-basis ancilla measurement outcome probabilities sum to $1$. -/
theorem xBasisProj_measure_born_probs_add {N : ℕ} {data anc : Fin N} (h : data ≠ anc) (θ : ℝ)
    (aVec bVec : Fin N → Bool) {ψ : QS N} (hanc : (pauliX anc).toLinearMap ψ = ψ)
    (hnorm : QuantumInformation.IsNormalizedState ψ) :
    ‖xBasisProj anc (bVec anc) (multiZRot (pairMask data anc) θ
        ((pauliXBool aVec).toLinearMap ((pauliZBool bVec).toLinearMap ψ)))‖ ^ 2 +
      ‖xBasisProj anc (!bVec anc) (multiZRot (pairMask data anc) θ
          ((pauliXBool aVec).toLinearMap ((pauliZBool bVec).toLinearMap ψ)))‖ ^ 2 = 1 := by
  rw [norm_sq_xBasisProj_measure_same h θ aVec bVec hanc hnorm,
    norm_sq_xBasisProj_measure_flip h θ aVec bVec hanc hnorm, Real.cos_sq_add_sin_sq]

end Papers.arxiv_2507_10395
