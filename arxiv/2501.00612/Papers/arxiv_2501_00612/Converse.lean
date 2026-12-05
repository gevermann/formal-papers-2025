module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis A. Lastras, Barry M. Trager, Jonathan
   Lenchner, Wojciech Szpankowski, Chai Wah Wu, Mark S. Squillante, Alexander Gray, "Breaking
   through the classical Shannon entropy limit: A new frontier through logical semantics",
   arXiv:2501.00612 (v1), https://arxiv.org/abs/2501.00612v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00612.LogicalEntropy
public import Papers.arxiv_2501_00612.PropositionalKernel

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.SourceCoding
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# I.i.d. Semantic Sources, Information-Theoretic Converse, and Corollaries

Formalization of the i.i.d. nested-kernel distribution, the information-theoretic converse lower
bounds for known-receiver one-way protocols and unknown-receiver multi-round interactive
protocols, the misinformation converse, and the semantic-level corollaries (No Need to Know,
Less is More, and Price of Misinformation) from Lastras et al., "Breaking through the classical
Shannon entropy limit: A new frontier through logical semantics" (`arXiv:2501.00612v1`).

## Main declarations
- `Papers.arxiv_2501_00612.localCellPMF`, `iidAssignPMF`, `assignToKernels`, `iidKernelPMF`,
  `iidFormulaPMF`, `iidFormulaPMF_inhabits_converse_hypotheses`,
  `expectedNormKernelSize_of_map_kernel_eq`, `entails_of_mem_support_of_map_kernel_eq`.
- `Papers.arxiv_2501_00612.knownReceiver_converse`, `knownReceiver_converse_of_strong`,
  `knownReceiver_converse_self`, `interactive_to_oneWay_simulation`, `unknownReceiver_converse`,
  `unknownReceiver_converse_of_strong`, `unknownReceiver_converse_self`.
- `Papers.arxiv_2501_00612.iidMisinfoKernelPMF`, `iidMisinfoFormulaPMF`,
  `misinformation_converse`, `no_need_to_know_converse`, `less_is_more_finite_m_threshold`,
  `less_is_more_kernel_sandwich`, `price_of_misinformation_converse_gt_ignorance`,
  `price_of_misinformation_unbounded_ratio`.

## Source correspondence & errata
- `science_arxiv_submission_12-31-24.tex` (`arXiv:2501.00612v1`,
  "Probabilistic model", "No Need to Know", "The Less is More paradox", and
  "The price of misinformation"). Errata: None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00612

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### I.i.d. Nested-Kernel Distribution -/

section IIDSource

/-- Pointwise probability weight on `Bool × Bool × Bool` for a single truth assignment under
the i.i.d. nested-kernel distribution with parameters `(p_s, p_q, p_r)`. -/
def localCellWeight (p_s p_q p_r : ℝ) : Bool × Bool × Bool → ℝ
  | (true, true, true) => p_s | (false, true, true) => p_q - p_s
  | (false, false, true) => p_r - p_q | (false, false, false) => 1 - p_r | _ => 0

/-- Definitional unfolding of `localCellWeight`. -/
lemma localCellWeight_def (p_s p_q p_r : ℝ) (c : Bool × Bool × Bool) :
    localCellWeight p_s p_q p_r c = match c with
      | (true, true, true) => p_s | (false, true, true) => p_q - p_s
      | (false, false, true) => p_r - p_q | (false, false, false) => 1 - p_r | _ => 0 := by
  rcases c with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

/-- Nonnegativity of `localCellWeight` when `0 ≤ p_s ≤ p_q ≤ p_r ≤ 1`. -/
lemma localCellWeight_nonneg {p_s p_q p_r : ℝ} (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q)
    (hqr : p_q ≤ p_r) (hr : p_r ≤ 1) (c : Bool × Bool × Bool) :
    0 ≤ localCellWeight p_s p_q p_r c := by
  rcases c with ⟨_ | _, _ | _, _ | _⟩ <;> simp [localCellWeight] <;> linarith

/-- The weights `localCellWeight p_s p_q p_r` sum to `1` over `Bool × Bool × Bool`. -/
lemma sum_localCellWeight (p_s p_q p_r : ℝ) :
    ∑ c : Bool × Bool × Bool, localCellWeight p_s p_q p_r c = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, localCellWeight]; ring

/-- Single-assignment nested-kernel probability mass function on `Bool × Bool × Bool`. -/
noncomputable def localCellPMF (p_s p_q p_r : ℝ) (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q)
    (hqr : p_q ≤ p_r) (hr : p_r ≤ 1) : PMF (Bool × Bool × Bool) :=
  PMF.ofFintype (fun c ↦ ENNReal.ofReal (localCellWeight p_s p_q p_r c)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ localCellWeight_nonneg hs hsq hqr hr c),
      sum_localCellWeight, ENNReal.ofReal_one])

/-- Definitional unfolding of `localCellPMF`. -/
lemma localCellPMF_def (p_s p_q p_r : ℝ) (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q) (hqr : p_q ≤ p_r)
    (hr : p_r ≤ 1) : localCellPMF p_s p_q p_r hs hsq hqr hr =
      PMF.ofFintype (fun c ↦ ENNReal.ofReal (localCellWeight p_s p_q p_r c)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ localCellWeight_nonneg hs hsq hqr hr c),
          sum_localCellWeight, ENNReal.ofReal_one]) := rfl

/-- Pointwise evaluation of `localCellPMF`. -/
@[simp, grind =] lemma localCellPMF_apply (p_s p_q p_r : ℝ) (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q)
    (hqr : p_q ≤ p_r) (hr : p_r ≤ 1) (c : Bool × Bool × Bool) :
    localCellPMF p_s p_q p_r hs hsq hqr hr c = ENNReal.ofReal (localCellWeight p_s p_q p_r c) :=
  PMF.ofFintype_apply _ c

/-- Real-valued probability mass of `localCellPMF` at `c`. -/
lemma localCellPMF_toReal_apply (p_s p_q p_r : ℝ) (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q)
    (hqr : p_q ≤ p_r) (hr : p_r ≤ 1) (c : Bool × Bool × Bool) :
    (localCellPMF p_s p_q p_r hs hsq hqr hr c).toReal = localCellWeight p_s p_q p_r c := by
  rw [localCellPMF_apply, ENNReal.toReal_ofReal (localCellWeight_nonneg hs hsq hqr hr c)]

/-- Every cell in the support of `localCellPMF` satisfies `c.1 ≤ c.2.1 ≤ c.2.2`. -/
lemma mem_support_localCellPMF_imp {p_s p_q p_r : ℝ} {hs : 0 ≤ p_s} {hsq : p_s ≤ p_q}
    {hqr : p_q ≤ p_r} {hr : p_r ≤ 1} {c : Bool × Bool × Bool}
    (hc : c ∈ (localCellPMF p_s p_q p_r hs hsq hqr hr).support) :
    (c.1 = true → c.2.1 = true) ∧ (c.2.1 = true → c.2.2 = true) := by
  rw [PMF.mem_support_iff, localCellPMF_apply] at hc
  rcases c with ⟨_ | _, _ | _, _ | _⟩ <;> simp [localCellWeight] at hc ⊢

/-- When `p_q = p_s`, every cell in the support of `localCellPMF` has `c.2.1 = c.1`. -/
lemma mem_support_localCellPMF_eq_of_eq {p_s p_q p_r : ℝ} {hs : 0 ≤ p_s} {hsq : p_s ≤ p_q}
    {hqr : p_q ≤ p_r} {hr : p_r ≤ 1} (heq : p_q = p_s) {c : Bool × Bool × Bool}
    (hc : c ∈ (localCellPMF p_s p_q p_r hs hsq hqr hr).support) : c.2.1 = c.1 := by
  subst heq; rw [PMF.mem_support_iff, localCellPMF_apply] at hc
  rcases c with ⟨_ | _, _ | _, _ | _⟩ <;> simp [localCellWeight] at hc ⊢

/-- I.i.d. product distribution over truth-assignment indicator triples. -/
noncomputable def iidAssignPMF (m : ℕ) (p_s p_q p_r : ℝ) (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q)
    (hqr : p_q ≤ p_r) (hr : p_r ≤ 1) : PMF (Assignment m → Bool × Bool × Bool) :=
  PMF.pi (fun _ : Assignment m ↦ localCellPMF p_s p_q p_r hs hsq hqr hr)

/-- Definitional unfolding of `iidAssignPMF`. -/
lemma iidAssignPMF_def (m : ℕ) (p_s p_q p_r : ℝ) (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q)
    (hqr : p_q ≤ p_r) (hr : p_r ≤ 1) : iidAssignPMF m p_s p_q p_r hs hsq hqr hr =
      PMF.pi (fun _ : Assignment m ↦ localCellPMF p_s p_q p_r hs hsq hqr hr) := rfl

/-- Pointwise evaluation of `iidAssignPMF`. -/
@[simp, grind =] lemma iidAssignPMF_apply (m : ℕ) (p_s p_q p_r : ℝ) (hs : 0 ≤ p_s)
    (hsq : p_s ≤ p_q) (hqr : p_q ≤ p_r) (hr : p_r ≤ 1) (f : Assignment m → Bool × Bool × Bool) :
    iidAssignPMF m p_s p_q p_r hs hsq hqr hr f =
      ∏ v : Assignment m, localCellPMF p_s p_q p_r hs hsq hqr hr (f v) := rfl

/-- Converts a triple of assignment indicator functions into semantic kernels `(K_s, K_q, K_r)`. -/
def assignToKernels {m : ℕ} (f : Assignment m → Bool × Bool × Bool) :
    Finset (Assignment m) × Finset (Assignment m) × Finset (Assignment m) :=
  (Finset.univ.filter (fun v ↦ (f v).1 = true), Finset.univ.filter (fun v ↦ (f v).2.1 = true),
   Finset.univ.filter (fun v ↦ (f v).2.2 = true))

/-- Definitional unfolding of `assignToKernels`. -/
lemma assignToKernels_def {m : ℕ} (f : Assignment m → Bool × Bool × Bool) :
    assignToKernels f = (Finset.univ.filter (fun v ↦ (f v).1 = true),
      Finset.univ.filter (fun v ↦ (f v).2.1 = true),
      Finset.univ.filter (fun v ↦ (f v).2.2 = true)) := rfl

/-- Converts a triple of semantic kernels `(K_s, K_q, K_r)` into assignment indicator triples. -/
def kernelsToAssign {m : ℕ}
    (K : Finset (Assignment m) × Finset (Assignment m) × Finset (Assignment m)) :
    Assignment m → Bool × Bool × Bool :=
  fun v ↦ (decide (v ∈ K.1), decide (v ∈ K.2.1), decide (v ∈ K.2.2))

/-- Definitional unfolding of `kernelsToAssign`. -/
lemma kernelsToAssign_def {m : ℕ}
    (K : Finset (Assignment m) × Finset (Assignment m) × Finset (Assignment m)) :
    kernelsToAssign K = fun v ↦ (decide (v ∈ K.1), decide (v ∈ K.2.1), decide (v ∈ K.2.2)) := rfl

/-- `kernelsToAssign` is a left inverse to `assignToKernels`. -/
@[simp] lemma kernelsToAssign_assignToKernels {m : ℕ} (f : Assignment m → Bool × Bool × Bool) :
    kernelsToAssign (assignToKernels f) = f := by
  funext v; simp only [kernelsToAssign_def, assignToKernels_def, Finset.mem_filter,
    Finset.mem_univ, true_and]; rcases f v with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

/-- `assignToKernels` is a left inverse to `kernelsToAssign`. -/
@[simp] lemma assignToKernels_kernelsToAssign {m : ℕ}
    (K : Finset (Assignment m) × Finset (Assignment m) × Finset (Assignment m)) :
    assignToKernels (kernelsToAssign K) = K := by
  rcases K with ⟨K₁, K₂, K₃⟩
  simp only [assignToKernels_def, kernelsToAssign_def, decide_eq_true_eq]; ext v <;> simp

/-- Evaluates a triple of formulas `(s, q, r)` at each truth assignment `v : Assignment m`. -/
def formulaToAssign {m : ℕ} (x : Formula m × Formula m × Formula m) :
    Assignment m → Bool × Bool × Bool :=
  fun v ↦ (PropositionalLogic.eval v x.1, PropositionalLogic.eval v x.2.1,
    PropositionalLogic.eval v x.2.2)

/-- Definitional unfolding of `formulaToAssign`. -/
lemma formulaToAssign_def {m : ℕ} (x : Formula m × Formula m × Formula m) :
    formulaToAssign x = fun v ↦ (PropositionalLogic.eval v x.1, PropositionalLogic.eval v x.2.1,
      PropositionalLogic.eval v x.2.2) := rfl

/-- Applying `kernelsToAssign` to the kernel triple of `x` recovers `formulaToAssign x`. -/
@[simp] lemma kernelsToAssign_kernel {m : ℕ} (x : Formula m × Formula m × Formula m) :
    kernelsToAssign (kernel x.1, kernel x.2.1, kernel x.2.2) = formulaToAssign x := by
  funext v; simp only [kernelsToAssign_def, formulaToAssign_def, mem_kernel_iff]
  cases PropositionalLogic.eval v x.1 <;> cases PropositionalLogic.eval v x.2.1 <;>
    cases PropositionalLogic.eval v x.2.2 <;> rfl

/-- Applying `assignToKernels` to `formulaToAssign x` recovers the kernel triple of `x`. -/
@[simp] lemma assignToKernels_formulaToAssign {m : ℕ} (x : Formula m × Formula m × Formula m) :
    assignToKernels (formulaToAssign x) = (kernel x.1, kernel x.2.1, kernel x.2.2) := by
  rw [← kernelsToAssign_kernel x, assignToKernels_kernelsToAssign]

/-- I.i.d. nested-kernel distribution over triples of semantic kernels `(K_s, K_q, K_r)`. -/
noncomputable def iidKernelPMF (m : ℕ) (p_s p_q p_r : ℝ) (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q)
    (hqr : p_q ≤ p_r) (hr : p_r ≤ 1) :
    PMF (Finset (Assignment m) × Finset (Assignment m) × Finset (Assignment m)) :=
  (iidAssignPMF m p_s p_q p_r hs hsq hqr hr).map assignToKernels

/-- Definitional unfolding of `iidKernelPMF`. -/
lemma iidKernelPMF_def (m : ℕ) (p_s p_q p_r : ℝ) (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q)
    (hqr : p_q ≤ p_r) (hr : p_r ≤ 1) : iidKernelPMF m p_s p_q p_r hs hsq hqr hr =
    (iidAssignPMF m p_s p_q p_r hs hsq hqr hr).map assignToKernels := rfl

/-- Canonical i.i.d. nested-kernel distribution over DNF formulas via `formulaOfKernel`. -/
noncomputable def iidFormulaPMF (m : ℕ) (p_s p_q p_r : ℝ) (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q)
    (hqr : p_q ≤ p_r) (hr : p_r ≤ 1) : PMF (Formula m × Formula m × Formula m) :=
  (iidKernelPMF m p_s p_q p_r hs hsq hqr hr).map
    fun K ↦ (formulaOfKernel K.1, formulaOfKernel K.2.1, formulaOfKernel K.2.2)

/-- Definitional unfolding of `iidFormulaPMF`. -/
lemma iidFormulaPMF_def (m : ℕ) (p_s p_q p_r : ℝ) (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q)
    (hqr : p_q ≤ p_r) (hr : p_r ≤ 1) : iidFormulaPMF m p_s p_q p_r hs hsq hqr hr =
    (iidKernelPMF m p_s p_q p_r hs hsq hqr hr).map
      fun K ↦ (formulaOfKernel K.1, formulaOfKernel K.2.1, formulaOfKernel K.2.2) := rfl

/-- Any formula distribution whose kernel pushforward equals `iidKernelPMF` pushes forward under
`formulaToAssign` to `iidAssignPMF`. -/
theorem map_formulaToAssign_eq_of_map_kernel_eq {m : ℕ} {p_s p_q p_r : ℝ}
    {hs : 0 ≤ p_s} {hsq : p_s ≤ p_q} {hqr : p_q ≤ p_r} {hr : p_r ≤ 1}
    {μ : PMF (Formula m × Formula m × Formula m)}
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidKernelPMF m p_s p_q p_r hs hsq hqr hr) :
    μ.map formulaToAssign = iidAssignPMF m p_s p_q p_r hs hsq hqr hr := by
  rw [show μ.map formulaToAssign =
      (μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2))).map kernelsToAssign by
        rw [PMF.map_comp]; congr 1; funext x; exact (kernelsToAssign_kernel x).symm,
    hμ, iidKernelPMF_def, PMF.map_comp,
    show kernelsToAssign ∘ assignToKernels = (id : (Assignment m → Bool × Bool × Bool) → _) from
      funext kernelsToAssign_assignToKernels, PMF.map_id]

private lemma mem_support_formulaToAssign_eval {m : ℕ} {p_s p_q p_r : ℝ}
    {hs : 0 ≤ p_s} {hsq : p_s ≤ p_q} {hqr : p_q ≤ p_r} {hr : p_r ≤ 1}
    {μ : PMF (Formula m × Formula m × Formula m)}
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidKernelPMF m p_s p_q p_r hs hsq hqr hr)
    {x : Formula m × Formula m × Formula m} (hx : x ∈ μ.support) (v : Assignment m) :
    formulaToAssign x v ∈ (localCellPMF p_s p_q p_r hs hsq hqr hr).support := by
  have hs' : formulaToAssign x ∈ (iidAssignPMF m p_s p_q p_r hs hsq hqr hr).support :=
    map_formulaToAssign_eq_of_map_kernel_eq hμ ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩
  rw [iidAssignPMF_def, PMF.support_pi] at hs'; exact hs' v (Set.mem_univ v)

private lemma sum_map_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (q : PMF α) (g : α → β) (w : β → ℝ) :
    ∑ b : β, (q.map g b).toReal * w b = ∑ a : α, (q a).toReal * w (g a) := by
  classical
  have h1 : ∀ b : β, (q.map g b).toReal = ∑ a : α, (if b = g a then q a else 0).toReal := fun b ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦ by
      split_ifs <;> [exact q.apply_ne_top a; exact ENNReal.zero_ne_top]]
  simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_eq_single (g a) (fun b _ hb ↦ by simp [hb])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))).trans (by simp)

private lemma sum_pi_eval_ennreal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (i : ι) (g : α i → ℝ≥0∞) :
    ∑ f : ∀ j, α j, PMF.pi p f * g (f i) = ∑ x : α i, p i x * g x := by
  let eqv : (α i × ∀ j : {j // j ≠ i}, α j.1) ≃ ∀ j : ι, α j := (Equiv.piSplitAt i α).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsplit : ∀ rest, PMF.pi p (eqv (x, rest)) * g (eqv (x, rest) i) =
      (p i x * g x) * PMF.pi (fun j : {j // j ≠ i} ↦ p j.1) rest := fun rest ↦ by
    have hi : eqv (x, rest) i = x := by simp [eqv]
    rw [hi, PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      hi, mul_right_comm]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {j : ι // j ≠ i} :=
      ⟨fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩,
       fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact (esub.symm.prod_comp (fun j ↦ p j.1 (eqv (x, rest) j.1))).symm.trans
      (Finset.prod_congr rfl fun j _ ↦ by have hjne : j.1 ≠ i := j.2; simp [eqv, esub, hjne])
  simp_rw [hsplit, ← Finset.mul_sum, show ∑ rest : ∀ j : {j // j ≠ i}, α j.1,
    PMF.pi (fun j : {j // j ≠ i} ↦ p j.1) rest = 1 by
      simpa [tsum_fintype] using (PMF.pi fun j : {j // j ≠ i} ↦ p j.1).tsum_coe, mul_one]

private lemma sum_pi_toReal_mul_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (i : ι) (g : α i → ℝ)
    (hg : ∀ x, 0 ≤ g x) :
    ∑ f : ∀ j, α j, (PMF.pi p f).toReal * g (f i) = ∑ x : α i, (p i x).toReal * g x := by
  have h := congrArg ENNReal.toReal (sum_pi_eval_ennreal p i (fun x ↦ ENNReal.ofReal (g x)))
  rw [ENNReal.toReal_sum
      (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum
      (fun _ _ ↦ ENNReal.mul_ne_top ((p i).apply_ne_top _) ENNReal.ofReal_ne_top)] at h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg _)] using h

private lemma card_assignment_iid (m : ℕ) : Fintype.card (Assignment m) = 2 ^ m := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private lemma expectedNormKernelSize_aux {m : ℕ} {p_s p_q p_r : ℝ}
    {hs : 0 ≤ p_s} {hsq : p_s ≤ p_q} {hqr : p_q ≤ p_r} {hr : p_r ≤ 1}
    {μ : PMF (Formula m × Formula m × Formula m)}
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidKernelPMF m p_s p_q p_r hs hsq hqr hr)
    (proj : Formula m × Formula m × Formula m → Formula m) (sel : Bool × Bool × Bool → Bool)
    (hsel : ∀ x : Formula m × Formula m × Formula m,
      kernel (proj x) = Finset.univ.filter (fun v ↦ sel (formulaToAssign x v) = true)) :
    expectedNormKernelSize μ proj = ∑ c : Bool × Bool × Bool,
      localCellWeight p_s p_q p_r c * (if sel c = true then 1 else 0) := by
  rw [expectedNormKernelSize_eq_sum_kernel,
    show μ.map (fun x ↦ kernel (proj x)) = (iidAssignPMF m p_s p_q p_r hs hsq hqr hr).map
        (fun f ↦ Finset.univ.filter (fun v ↦ sel (f v) = true)) by
      rw [← map_formulaToAssign_eq_of_map_kernel_eq hμ, PMF.map_comp]
      exact congrFun (congrArg PMF.map (funext hsel)) _, sum_map_toReal_mul]
  simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_div_assoc', Finset.mul_sum, ← Finset.sum_div]; rw [Finset.sum_comm]
  simp_rw [iidAssignPMF_def, sum_pi_toReal_mul_eval
    (fun _ : Assignment m ↦ localCellPMF p_s p_q p_r hs hsq hqr hr) _
    (fun c ↦ if sel c = true then (1 : ℝ) else 0) (fun _ ↦ by split_ifs <;> norm_num),
    localCellPMF_toReal_apply, Finset.sum_const, Finset.card_univ, card_assignment_iid m,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- For any formula distribution `μ` whose kernel pushforward equals `iidKernelPMF`, the expected
normalized kernel sizes of the three components equal `p_s`, `p_q`, and `p_r`. -/
theorem expectedNormKernelSize_of_map_kernel_eq {m : ℕ} {p_s p_q p_r : ℝ}
    {hs : 0 ≤ p_s} {hsq : p_s ≤ p_q} {hqr : p_q ≤ p_r} {hr : p_r ≤ 1}
    {μ : PMF (Formula m × Formula m × Formula m)}
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidKernelPMF m p_s p_q p_r hs hsq hqr hr) :
    expectedNormKernelSize μ Prod.fst = p_s ∧
      expectedNormKernelSize μ (fun x ↦ x.2.1) = p_q ∧
      expectedNormKernelSize μ (fun x ↦ x.2.2) = p_r := by
  have hk : ∀ (proj : Formula m × Formula m × Formula m → Formula m)
      (sel : Bool × Bool × Bool → Bool),
      (∀ x v, PropositionalLogic.eval v (proj x) = sel (formulaToAssign x v)) →
      expectedNormKernelSize μ proj = ∑ c : Bool × Bool × Bool,
        localCellWeight p_s p_q p_r c * (if sel c = true then 1 else 0) :=
    fun proj sel h ↦ expectedNormKernelSize_aux hμ proj sel fun x ↦ Finset.ext fun v ↦ by
      rw [mem_kernel_iff, Finset.mem_filter]; simp [h x v]
  refine ⟨?_, ?_, ?_⟩ <;> [rw [hk Prod.fst (fun c ↦ c.1) (fun _ _ ↦ rfl)];
    rw [hk (fun x ↦ x.2.1) (fun c ↦ c.2.1) (fun _ _ ↦ rfl)];
    rw [hk (fun x ↦ x.2.2) (fun c ↦ c.2.2) (fun _ _ ↦ rfl)]] <;>
    (simp only [Fintype.sum_prod_type, Fintype.sum_bool, localCellWeight, ↓reduceIte,
      Bool.false_eq_true]; ring)

/-- Every triple `(S, Q, R)` in the support of any distribution pushing forward to `iidKernelPMF`
satisfies the nested entailments `S ⊢ Q` and `Q ⊢ R`. -/
theorem entails_of_mem_support_of_map_kernel_eq {m : ℕ} {p_s p_q p_r : ℝ}
    {hs : 0 ≤ p_s} {hsq : p_s ≤ p_q} {hqr : p_q ≤ p_r} {hr : p_r ≤ 1}
    {μ : PMF (Formula m × Formula m × Formula m)}
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidKernelPMF m p_s p_q p_r hs hsq hqr hr)
    {x : Formula m × Formula m × Formula m} (hx : x ∈ μ.support) :
    PropositionalLogic.Entails x.1 x.2.1 ∧ PropositionalLogic.Entails x.2.1 x.2.2 := by
  rw [entails_iff_kernel_subset, entails_iff_kernel_subset]
  exact ⟨fun v hv ↦ by
      rw [mem_kernel_iff] at hv ⊢
      exact (mem_support_localCellPMF_imp (mem_support_formulaToAssign_eval hμ hx v)).1 hv,
    fun v hv ↦ by
      rw [mem_kernel_iff] at hv ⊢
      exact (mem_support_localCellPMF_imp (mem_support_formulaToAssign_eval hμ hx v)).2 hv⟩

/-- When `p_q = p_s`, every triple `(S, Q, R)` in the support of any distribution pushing forward
to `iidKernelPMF` has `kernel Q = kernel S` (hence `SemEquiv Q S`). -/
theorem semEquiv_of_mem_support_of_map_kernel_eq_self {m : ℕ} {p_s p_q p_r : ℝ}
    {hs : 0 ≤ p_s} {hsq : p_s ≤ p_q} {hqr : p_q ≤ p_r} {hr : p_r ≤ 1}
    (heq : p_q = p_s) {μ : PMF (Formula m × Formula m × Formula m)}
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidKernelPMF m p_s p_q p_r hs hsq hqr hr)
    {x : Formula m × Formula m × Formula m} (hx : x ∈ μ.support) :
    kernel x.2.1 = kernel x.1 ∧ PropositionalLogic.SemEquiv x.2.1 x.1 := by
  have hker : kernel x.2.1 = kernel x.1 := Finset.ext fun v ↦ by
    have hv := mem_support_localCellPMF_eq_of_eq heq (mem_support_formulaToAssign_eval hμ hx v)
    simp only [mem_kernel_iff]
    change (formulaToAssign x v).2.1 = true ↔ (formulaToAssign x v).1 = true; rw [hv]
  exact ⟨hker, (semEquiv_iff_kernel_eq x.2.1 x.1).mpr hker⟩

/-- Non-vacuity witness: `iidFormulaPMF` simultaneously satisfies all converse hypotheses. -/
theorem iidFormulaPMF_inhabits_converse_hypotheses (m : ℕ) (p_s p_q p_r : ℝ)
    (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q) (hqr : p_q ≤ p_r) (hr : p_r ≤ 1) :
    let μ₀ := iidFormulaPMF m p_s p_q p_r hs hsq hqr hr
    μ₀.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
        iidKernelPMF m p_s p_q p_r hs hsq hqr hr ∧
      (∀ x ∈ μ₀.support, ∀ y ∈ μ₀.support, kernel x.2.2 = kernel y.2.2 → x.2.2 = y.2.2) ∧
      (∀ x ∈ μ₀.support,
        PropositionalLogic.Entails x.1 x.2.1 ∧ PropositionalLogic.Entails x.2.1 x.2.2) ∧
      (p_q = p_s → ∀ x ∈ μ₀.support, x.2.1 = x.1) ∧
      expectedNormKernelSize μ₀ Prod.fst = p_s ∧
      expectedNormKernelSize μ₀ (fun x ↦ x.2.1) = p_q ∧
      expectedNormKernelSize μ₀ (fun x ↦ x.2.2) = p_r := by
  dsimp only
  have hmap : (iidFormulaPMF m p_s p_q p_r hs hsq hqr hr).map
      (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidKernelPMF m p_s p_q p_r hs hsq hqr hr := by
    rw [iidFormulaPMF_def, PMF.map_comp, show ((fun x : Formula m × Formula m × Formula m ↦
        (kernel x.1, kernel x.2.1, kernel x.2.2)) ∘
        fun K ↦ (formulaOfKernel K.1, formulaOfKernel K.2.1, formulaOfKernel K.2.2)) = id from
      funext fun K ↦ by simp [kernel_formulaOfKernel], PMF.map_id]
  obtain ⟨hs_exp, hq_exp, hr_exp⟩ := expectedNormKernelSize_of_map_kernel_eq hmap
  refine ⟨hmap, fun x hx y hy hker ↦ ?_,
    fun x hx ↦ entails_of_mem_support_of_map_kernel_eq hmap hx,
    fun heq x hx ↦ ?_, hs_exp, hq_exp, hr_exp⟩
  · rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨Kx, _, rfl⟩
    rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨Ky, _, rfl⟩
    simp only [kernel_formulaOfKernel] at hker; simp only [hker]
  · have hker := (semEquiv_of_mem_support_of_map_kernel_eq_self heq hmap hx).1
    rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨K, _, rfl⟩
    simp only [kernel_formulaOfKernel] at hker; simp only [hker]

end IIDSource

/-! ### Information-Theoretic Converse Lower Bounds -/

section ConverseBounds

local notation "md" => Measurable.of_discrete.aemeasurable

private lemma toMeasure_real_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (A : Set α) :
    p.toMeasure.real A = by classical exact ∑ a : α, if a ∈ A then (p a).toReal else 0 := by
  classical
  rw [Measure.real, ← show (Finset.univ.filter (· ∈ A) : Set α) = A by ext a; simp,
    ← sum_measure_singleton, ENNReal.toReal_sum fun a _ ↦ measure_ne_top p.toMeasure {a},
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ ↦ by
    by_cases ha : a ∈ A <;> simp [ha, p.toMeasure_apply_singleton a (measurableSet_singleton a)]

private lemma measureReal_preimage_eq_sum {Ω α : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (S : Finset α) :
    P.real {ω | X ω ∈ S} = ∑ a ∈ S, P.real {ω | X ω = a} := by
  classical
  rw [show {ω | X ω ∈ S} = ⋃ a ∈ S, {ω | X ω = a} by ext ω; simp]
  exact measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω ha hb ↦
    hab ((ha : X ω = a).symm.trans hb)) (fun _ _ ↦ MeasurableSet.of_discrete)

private lemma map_measureReal_singleton {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure Ω) (f : Ω → α)
    (hf : Measurable f) (a : α) : (P.map f).real {a} = P.real {ω | f ω = a} :=
  congrArg ENNReal.toReal (Measure.map_apply hf (measurableSet_singleton a))

private lemma map_snd_measureReal_singleton {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : Measure Ω) (f : Ω → α × β) (hf : Measurable f) (b : β) :
    (P.map f).snd.real {b} = P.real {ω | (f ω).2 = b} :=
  (congrArg ENNReal.toReal (Measure.snd_apply (measurableSet_singleton b))).trans (congrArg
    ENNReal.toReal (Measure.map_apply hf (measurableSet_preimage measurable_snd
      (measurableSet_singleton b))))

private lemma condEntropyRVReal_chain_fin {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)]
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ∀ k : Fin n, Ω → α k} (hU : ∀ k, AEMeasurable (U k) P)
    {W : Ω → β} (hW : AEMeasurable W P) :
    InformationTheory.condEntropyRVReal (fun ω (k : Fin n) ↦ U k ω) W P = ∑ k : Fin n,
      InformationTheory.condEntropyRVReal (U k)
        (fun ω ↦ ((fun j : Fin k.val ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ ω), W ω)) P := by
  induction n with
  | zero => rw [Finset.univ_eq_empty, Finset.sum_empty,
      show (fun ω (k : Fin 0) ↦ U k ω) = fun _ ↦ default from funext fun _ ↦ Unique.eq_default _,
      InformationTheory.condEntropyRVReal_const_left default hW]
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), α k) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    rw [← InformationTheory.condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval hU) hW,
      ← show (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) =
          e ∘ fun ω (k : Fin (m + 1)) ↦ U k ω by funext ω; ext1 <;> [rfl; (funext j; rfl)],
      InformationTheory.condEntropyRVReal_prod_left (hU (Fin.last m))
        (AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc) hW,
      ih (fun j ↦ hU j.castSucc), Fin.sum_univ_castSucc]; rfl

private lemma map_pi_coordwise_cell {ι : Type*} [Fintype ι] {β : Type*}
    (q : PMF (Bool × Bool × Bool)) (g : Bool × Bool × Bool → β) :
    (PMF.pi (fun _ : ι ↦ q)).map (fun (ω : ι → Bool × Bool × Bool) (i : ι) ↦ g (ω i)) =
      PMF.pi (fun _ : ι ↦ q.map g) := by
  classical
  ext y; rw [PMF.map_apply, tsum_fintype, PMF.pi_apply,
    Finset.sum_congr rfl (g := fun ω : ι → Bool × Bool × Bool ↦
      ∏ i : ι, (if y i = g (ω i) then q (ω i) else 0)) (fun ω _ ↦ ?_),
    (Fintype.prod_sum (fun i (c : Bool × Bool × Bool) ↦ if y i = g c then q c else 0)).symm]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [PMF.map_apply, tsum_fintype]
  · by_cases h : y = (fun i ↦ g (ω i))
    · subst h; simp [PMF.pi_apply]
    · obtain ⟨i₀, hi₀⟩ : ∃ i : ι, y i ≠ g (ω i) := by by_contra! hall; exact h (funext hall)
      rw [ite_eq_right h]; exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)).symm

private lemma shannonEntropyRVReal_pi_coordwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    {δ : Type*} [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (q : PMF (Bool × Bool × Bool)) (h : Bool × Bool × Bool → δ) :
    InformationTheory.shannonEntropyRVReal (fun (ω : ι → Bool × Bool × Bool) (i : ι) ↦ h (ω i))
        (PMF.pi (fun _ : ι ↦ q)).toMeasure =
      ∑ i : ι, InformationTheory.shannonEntropyRVReal (fun ω : ι → Bool × Bool × Bool ↦ h (ω i))
        (PMF.pi (fun _ : ι ↦ q)).toMeasure := by
  classical
  have hbase := InformationTheory.pmfEntropyBase_pi 2 (fun _ : ι ↦ q.map h)
  simp only [InformationTheory.pmfEntropyBase_def, ← Finset.sum_div] at hbase
  have hsingle : ∀ i : ι, (PMF.pi (fun _ : ι ↦ q)).map (fun ω : ι → Bool × Bool × Bool ↦ h (ω i)) =
      q.map h := fun i ↦ by
    ext b; rw [PMF.map_apply, tsum_fintype, PMF.map_apply, tsum_fintype]
    simpa only [mul_ite, mul_one, mul_zero] using
      sum_pi_eval_ennreal (fun _ : ι ↦ q) i (fun c ↦ if b = h c then (1 : ℝ≥0∞) else 0)
  simp_rw [InformationTheory.shannonEntropyRVReal_def,
    PMF.toMeasure_map _ (PMF.pi (fun _ : ι ↦ q)) Measurable.of_discrete, hsingle,
    map_pi_coordwise_cell, InformationTheory.shannonEntropyReal_toMeasure,
    InformationTheory.pmfShannonEntropyReal_def]
  exact (div_left_inj₀ (Real.log_pos (by norm_num)).ne').mp hbase

private lemma condEntropyRVReal_pi_coordwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (q : PMF (Bool × Bool × Bool)) (g₁ : Bool × Bool × Bool → α)
    (g₂ : Bool × Bool × Bool → β) :
    InformationTheory.condEntropyRVReal (fun (ω : ι → Bool × Bool × Bool) (i : ι) ↦ g₁ (ω i))
        (fun (ω : ι → Bool × Bool × Bool) (i : ι) ↦ g₂ (ω i))
        (PMF.pi (fun _ : ι ↦ q)).toMeasure =
      ∑ i : ι, InformationTheory.condEntropyRVReal (fun ω : ι → Bool × Bool × Bool ↦ g₁ (ω i))
        (fun ω : ι → Bool × Bool × Bool ↦ g₂ (ω i)) (PMF.pi (fun _ : ι ↦ q)).toMeasure := by
  let P : Measure (ι → Bool × Bool × Bool) := (PMF.pi (fun _ : ι ↦ q)).toMeasure
  let e : ((ι → α) × (ι → β)) ≃ᵐ (ι → α × β) :=
    ⟨⟨fun p i ↦ (p.1 i, p.2 i), fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2),
      fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩, Measurable.of_discrete, Measurable.of_discrete⟩
  have hm : AEMeasurable
      (fun x : ι → Bool × Bool × Bool ↦ (fun i ↦ g₁ (x i), fun i ↦ g₂ (x i))) P :=
    Measurable.aemeasurable Measurable.of_discrete
  have hprod := (InformationTheory.shannonEntropyRVReal_comp_equiv e hm).symm
  rw [InformationTheory.shannonEntropyRVReal_prod_eq_right md md] at hprod
  have h1 : InformationTheory.shannonEntropyRVReal (fun ω i ↦ (g₁ (ω i), g₂ (ω i))) P =
      ∑ i, InformationTheory.shannonEntropyRVReal (fun ω ↦ (g₁ (ω i), g₂ (ω i))) P :=
    shannonEntropyRVReal_pi_coordwise q (fun c ↦ (g₁ c, g₂ c))
  have h2 : InformationTheory.shannonEntropyRVReal (fun ω i ↦ g₂ (ω i)) P =
      ∑ i, InformationTheory.shannonEntropyRVReal (fun ω ↦ g₂ (ω i)) P :=
    shannonEntropyRVReal_pi_coordwise q g₂
  have h3 : ∀ i : ι, InformationTheory.shannonEntropyRVReal (fun ω ↦ (g₁ (ω i), g₂ (ω i))) P =
      InformationTheory.shannonEntropyRVReal (fun ω ↦ g₂ (ω i)) P +
        InformationTheory.condEntropyRVReal (fun ω ↦ g₁ (ω i)) (fun ω ↦ g₂ (ω i)) P :=
    fun i ↦ InformationTheory.shannonEntropyRVReal_prod_eq_right md md
  rw [Finset.sum_congr rfl fun i _ ↦ h3 i, Finset.sum_add_distrib] at h1
  change _ = InformationTheory.shannonEntropyRVReal (fun ω i ↦ (g₁ (ω i), g₂ (ω i))) P at hprod
  change InformationTheory.condEntropyRVReal (fun ω i ↦ g₁ (ω i)) (fun ω i ↦ g₂ (ω i)) P =
    ∑ i, InformationTheory.condEntropyRVReal (fun ω ↦ g₁ (ω i)) (fun ω ↦ g₂ (ω i)) P
  linarith

private lemma condMutualInfoRVReal_pi_superadditive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β δ : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]
    (q : PMF (Bool × Bool × Bool)) (g₁ : Bool × Bool × Bool → α)
    (g₂ : Bool × Bool × Bool → δ) (V : (ι → Bool × Bool × Bool) → (ι → β)) :
    ∑ i : ι, InformationTheory.condMutualInfoRVReal (fun ω : ι → Bool × Bool × Bool ↦ g₁ (ω i))
        (fun ω : ι → Bool × Bool × Bool ↦ V ω i) (fun ω : ι → Bool × Bool × Bool ↦ g₂ (ω i))
        (PMF.pi (fun _ : ι ↦ q)).toMeasure ≤
      InformationTheory.condMutualInfoRVReal (fun (ω : ι → Bool × Bool × Bool) (i : ι) ↦ g₁ (ω i))
        V (fun (ω : ι → Bool × Bool × Bool) (i : ι) ↦ g₂ (ω i))
        (PMF.pi (fun _ : ι ↦ q)).toMeasure := by
  let P : Measure (ι → Bool × Bool × Bool) := (PMF.pi (fun _ : ι ↦ q)).toMeasure
  have hU : AEMeasurable (fun (ω : ι → Bool × Bool × Bool) (i : ι) ↦ g₁ (ω i)) P := md
  have hV : AEMeasurable V P := md; have hZ : AEMeasurable (fun ω i ↦ g₂ (ω i)) P := md
  rw [InformationTheory.condMutualInfoRVReal_eq_cond_sub hU hV hZ,
    condEntropyRVReal_pi_coordwise q g₁ g₂]
  let n := Fintype.card ι; let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let eA : (ι → α) ≃ᵐ (Fin n → α) := ⟨⟨fun f k ↦ f (e k), fun f i ↦ f (e.symm i),
    fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩,
    Measurable.of_discrete, Measurable.of_discrete⟩
  let eBZ : ((ι → β) × (ι → δ)) ≃ᵐ (Fin n → β × δ) :=
    ⟨⟨fun p k ↦ (p.1 (e k), p.2 (e k)),
      fun f ↦ (fun i ↦ (f (e.symm i)).1, fun i ↦ (f (e.symm i)).2),
      fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp),
      fun _ ↦ funext fun _ ↦ by simp⟩, Measurable.of_discrete, Measurable.of_discrete⟩
  have hchain : InformationTheory.condEntropyRVReal
      (fun (ω : ι → Bool × Bool × Bool) (i : ι) ↦ g₁ (ω i))
      (fun ω : ι → Bool × Bool × Bool ↦ (V ω, fun i ↦ g₂ (ω i))) P ≤
      ∑ i : ι, InformationTheory.condEntropyRVReal (fun ω : ι → Bool × Bool × Bool ↦ g₁ (ω i))
        (fun ω : ι → Bool × Bool × Bool ↦ (V ω i, g₂ (ω i))) P := by
    rw [← InformationTheory.condEntropyRVReal_comp_equiv_left eA hU (hV.prodMk hZ),
      ← InformationTheory.condEntropyRVReal_comp_equiv_right eBZ
        (eA.measurable.comp_aemeasurable hU) (hV.prodMk hZ)]
    change InformationTheory.condEntropyRVReal (fun ω (k : Fin n) ↦ g₁ (ω (e k)))
      (fun ω (k : Fin n) ↦ (V ω (e k), g₂ (ω (e k)))) P ≤ _
    rw [condEntropyRVReal_chain_fin (fun _ ↦ md) md, ← e.sum_comp]
    exact Finset.sum_le_sum fun k _ ↦ InformationTheory.condEntropyRVReal_le_comp_right md md
      (h := fun p : (Fin k.val → α) × (Fin n → β × δ) ↦ p.2 k) Measurable.of_discrete
  have hterm : ∀ i : ι,
      InformationTheory.condMutualInfoRVReal (fun ω : ι → Bool × Bool × Bool ↦ g₁ (ω i))
        (fun ω ↦ V ω i) (fun ω ↦ g₂ (ω i)) P =
      InformationTheory.condEntropyRVReal (fun ω ↦ g₁ (ω i)) (fun ω ↦ g₂ (ω i)) P -
        InformationTheory.condEntropyRVReal (fun ω ↦ g₁ (ω i)) (fun ω ↦ (V ω i, g₂ (ω i))) P :=
    fun i ↦ InformationTheory.condMutualInfoRVReal_eq_cond_sub md md md
  change ∑ i, InformationTheory.condMutualInfoRVReal _ _ _ P ≤ _
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib]; linarith

private lemma sum_filter_ne_zero_subtype {α : Type*} [Fintype α]
    (w : α → ℝ) (f : α → ℝ) (hf0 : ∀ a, w a = 0 → f a = 0) :
    ∑ a : α, f a = by classical exact ∑ z : ↥(Finset.univ.filter fun a ↦ w a ≠ 0), f z.1 := by
  classical
  rw [Finset.sum_coe_sort _ f, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : w a = 0 <;> simp [h, hf0 a]

private lemma condEntropyRVReal_le_expected_length_of_prefixFree
    {Ω Y : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ_Ω : PMF Ω) (V : Ω → Y) (W : Ω → List Bool)
    (hpf : ∀ ω₁ ∈ μ_Ω.support, ∀ ω₂ ∈ μ_Ω.support, V ω₁ = V ω₂ → W ω₁ <+: W ω₂ → W ω₁ = W ω₂) :
    let N := (Finset.univ.image W).card
    let eW : ↥(Finset.univ.image W) ≃ Fin N := (Finset.univ.image W).equivFin
    let W_fin : Ω → Fin N := fun ω ↦ eW ⟨W ω, Finset.mem_image_of_mem W (Finset.mem_univ ω)⟩
    InformationTheory.condEntropyRVReal W_fin V μ_Ω.toMeasure / Real.log 2 ≤
      ∑ ω : Ω, (μ_Ω ω).toReal * ((W ω).length : ℝ) := by
  classical
  dsimp only
  let N := (Finset.univ.image W).card
  let eW : ↥(Finset.univ.image W) ≃ Fin N := (Finset.univ.image W).equivFin
  let W_fin : Ω → Fin N := fun ω ↦ eW ⟨W ω, Finset.mem_image_of_mem W (Finset.mem_univ ω)⟩
  let P : Measure Ω := μ_Ω.toMeasure; let ρ : Measure (Fin N × Y) := P.map (fun ω ↦ (W_fin ω, V ω))
  have hW_val : ∀ ω : Ω, (eW.symm (W_fin ω)).1 = W ω := fun ω ↦ by simp [W_fin]
  have hρ_atom : ∀ (k : Fin N) (y : Y),
      ρ.real {(k, y)} = ∑ ω : Ω, if W_fin ω = k ∧ V ω = y then (μ_Ω ω).toReal else 0 := fun k y ↦ by
    rw [map_measureReal_singleton P _ Measurable.of_discrete (k, y), toMeasure_real_eq_sum]
    exact Finset.sum_congr rfl fun ω _ ↦ by simp [Prod.ext_iff]
  have hρ_snd : ∀ y : Y, ρ.snd.real {y} = ∑ k : Fin N, ρ.real {(k, y)} := fun y ↦ by
    rw [map_snd_measureReal_singleton P _ Measurable.of_discrete y, toMeasure_real_eq_sum]
    simp_rw [hρ_atom]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hy : V ω = y <;> simp [hy]
  have hy_bound : ∀ y : Y,
      (∑ k : Fin N, ρ.real {(k, y)} * Real.log (ρ.snd.real {y} / ρ.real {(k, y)})) / Real.log 2 ≤
        ∑ k : Fin N, ρ.real {(k, y)} * (((eW.symm k).1.length : ℝ)) := fun y ↦ by
    rcases (measureReal_nonneg (μ := ρ.snd) (s := {y})).eq_or_lt with hy0 | hy_pos
    · have hk0 : ∀ k : Fin N, ρ.real {(k, y)} = 0 := fun k ↦
        le_antisymm ((Finset.single_le_sum (f := fun k : Fin N ↦ ρ.real {(k, y)})
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ k)).trans (by rw [← hρ_snd y, ← hy0]))
          measureReal_nonneg
      simp [hk0]
    · let S_y := ↥(Finset.univ.filter (fun k : Fin N ↦ ρ.real {(k, y)} ≠ 0))
      have hS_sum : ∑ z : S_y, ρ.real {(z.1, y)} = ρ.snd.real {y} := by
        rw [← sum_filter_ne_zero_subtype _ (fun k ↦ ρ.real {(k, y)}) (fun _ h ↦ h), hρ_snd y]
      let q : PMF S_y := PMF.ofFintype
        (fun z ↦ ENNReal.ofReal (ρ.real {(z.1, y)} / ρ.snd.real {y})) (by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg measureReal_nonneg hy_pos.le),
            ← Finset.sum_div, hS_sum, div_self hy_pos.ne', ENNReal.ofReal_one])
      have hq_toReal : ∀ z : S_y, (q z).toReal = ρ.real {(z.1, y)} / ρ.snd.real {y} := fun z ↦ by
        rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg hy_pos.le)]
      have hc_pf : InformationTheory.IsPrefixFreeCode (fun z : S_y ↦ (eW.symm z.1).1) := by
        rw [InformationTheory.isPrefixFreeCode_iff_forall_prefix]; intro z₁ z₂ hpref
        have hex : ∀ z : S_y, ∃ ω ∈ μ_Ω.support, W_fin ω = z.1 ∧ V ω = y := fun z ↦ by
          by_contra! hno; exact (Finset.mem_filter.mp z.2).2 (by
            rw [hρ_atom]; exact Finset.sum_eq_zero fun ω _ ↦ by
              by_cases hc : W_fin ω = z.1 ∧ V ω = y
              · simp [hc, (μ_Ω.apply_eq_zero_iff ω).mpr fun hm ↦ hno ω hm hc.1 hc.2]
              · simp [hc])
        rcases hex z₁ with ⟨ω₁, hω₁, hW₁, hV₁⟩; rcases hex z₂ with ⟨ω₂, hω₂, hW₂, hV₂⟩
        rw [← hW₁, hW_val, ← hW₂, hW_val] at hpref
        have heq_w : (eW.symm z₁.1).1 = (eW.symm z₂.1).1 :=
          hW₁ ▸ hW₂ ▸ (hW_val ω₁).trans ((hpf ω₁ hω₁ ω₂ hω₂ (hV₁.trans hV₂.symm) hpref).trans
            (hW_val ω₂).symm)
        exact Subtype.ext (eW.symm.injective (Subtype.ext heq_w))
      have hcard2 : 2 ≤ Fintype.card Bool := by decide
      have hshannon := mul_le_mul_of_nonneg_left
        (by simpa [Fintype.card_bool] using
          InformationTheory.IsPrefixFreeCode.pmfEntropyBase_le_expectedCodeLength hcard2 q hc_pf)
        hy_pos.le
      rw [InformationTheory.pmfEntropyBase_def, InformationTheory.expectedCodeLength_def,
        mul_div_assoc', Finset.mul_sum, Finset.mul_sum] at hshannon
      have hL : (∑ z : S_y, ρ.snd.real {y} * (q z).toReal.negMulLog) =
          ∑ k : Fin N, ρ.real {(k, y)} * Real.log (ρ.snd.real {y} / ρ.real {(k, y)}) := by
        rw [sum_filter_ne_zero_subtype (fun k ↦ ρ.real {(k, y)})
          (fun k ↦ ρ.real {(k, y)} * Real.log (ρ.snd.real {y} / ρ.real {(k, y)}))
          (fun _ h ↦ by rw [h, zero_mul])]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hz_pos : 0 < ρ.real {(z.1, y)} :=
          lt_of_le_of_ne measureReal_nonneg (Ne.symm (Finset.mem_filter.mp z.2).2)
        rw [hq_toReal z, Real.negMulLog, Real.log_div hz_pos.ne' hy_pos.ne',
          Real.log_div hy_pos.ne' hz_pos.ne']; field_simp [hy_pos.ne']; ring
      have hR : (∑ z : S_y, ρ.snd.real {y} * ((q z).toReal * ((eW.symm z.1).1.length : ℝ))) =
          ∑ k : Fin N, ρ.real {(k, y)} * ((eW.symm k).1.length : ℝ) := by
        rw [sum_filter_ne_zero_subtype (fun k ↦ ρ.real {(k, y)})
          (fun k ↦ ρ.real {(k, y)} * ((eW.symm k).1.length : ℝ))
          (fun _ h ↦ by rw [h, zero_mul])]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [hq_toReal z]; field_simp [hy_pos.ne']
      exact (congrArg (· / Real.log 2) hL).symm.trans_le (hshannon.trans_eq hR)
  change InformationTheory.condEntropyRVReal W_fin V P / Real.log 2 ≤ _
  rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def,
    Finset.sum_div]
  refine (Finset.sum_le_sum fun y _ ↦ hy_bound y).trans_eq ?_
  simp_rw [hρ_atom, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.sum_eq_single (V ω) (fun y _ hy ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hy.symm])
    (fun h ↦ False.elim (h (Finset.mem_univ _))),
    Finset.sum_eq_single (W_fin ω) (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp [hW_val ω]

private lemma mul_log_div_add_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log ((a + b) / a) + b * Real.log ((a + b) / b) =
      (a + b) * Real.binEntropy (a / (a + b)) := by
  rcases ha.eq_or_lt with rfl | ha0
  · by_cases hb0 : b = 0 <;> [ (subst hb0; simp); simp [div_self hb0]]
  rcases hb.eq_or_lt with rfl | hb0; · simp [div_self ha0.ne']
  have hsem := logicalSemanticEntropy_eq_mul_binEntropy ha0.le hb0.le
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [logicalSemanticEntropy_def, Real.logb, Real.logb] at hsem
  have hmul := congrArg (· * Real.log 2) hsem
  field_simp [hlog2.ne'] at hmul; linarith

private lemma mul_log_self_div (x : ℝ) : x * Real.log (x / x) = 0 := by
  by_cases hx : x = 0 <;> simp [hx, div_self]

private lemma iidAssignPMF_measureReal_coord (m : ℕ) (p_s p_q p_r : ℝ)
    (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q) (hqr : p_q ≤ p_r) (hr : p_r ≤ 1)
    (v : Assignment m) (S : Finset (Bool × Bool × Bool)) :
    (iidAssignPMF m p_s p_q p_r hs hsq hqr hr).toMeasure.real {ω | ω v ∈ S} =
      ∑ c : Bool × Bool × Bool, if c ∈ S then localCellWeight p_s p_q p_r c else 0 := by
  rw [toMeasure_real_eq_sum, iidAssignPMF_def]
  refine (Finset.sum_congr rfl fun ω _ ↦ by by_cases h : ω v ∈ S <;> simp [h]).trans
    ((sum_pi_toReal_mul_eval (fun _ : Assignment m ↦ localCellPMF p_s p_q p_r hs hsq hqr hr) v
      (fun c ↦ if c ∈ S then (1 : ℝ) else 0) (fun _ ↦ by split_ifs <;> norm_num)).trans
      (Finset.sum_congr rfl fun c _ ↦ by
        rw [localCellPMF_toReal_apply]; by_cases h : c ∈ S <;> simp [h]))

private lemma coord_condMutualInfoRVReal_ge_logicalSemanticEntropy (m : ℕ) (p_s p_q p_r : ℝ)
    (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q) (hqr : p_q ≤ p_r) (hr : p_r ≤ 1)
    (S_hat : (Assignment m → Bool × Bool × Bool) → Assignment m → Bool)
    (h_imp1 : ∀ ω ∈ (iidAssignPMF m p_s p_q p_r hs hsq hqr hr).support,
      ∀ v : Assignment m, (ω v).1 = true → S_hat ω v = true)
    (h_imp2 : ∀ ω ∈ (iidAssignPMF m p_s p_q p_r hs hsq hqr hr).support,
      ∀ v : Assignment m, S_hat ω v = true → (ω v).2.2 = true → (ω v).2.1 = true)
    (v : Assignment m) :
    logicalSemanticEntropy p_s (p_r - p_q) ≤
      InformationTheory.condMutualInfoRVReal
        (fun ω : Assignment m → Bool × Bool × Bool ↦ ((ω v).1, (ω v).2.1))
        (fun ω ↦ S_hat ω v) (fun ω ↦ (ω v).2.2)
        (iidAssignPMF m p_s p_q p_r hs hsq hqr hr).toMeasure / Real.log 2 := by
  classical
  let μ_assign := iidAssignPMF m p_s p_q p_r hs hsq hqr hr
  let P : Measure (Assignment m → Bool × Bool × Bool) := μ_assign.toMeasure
  let U : (Assignment m → Bool × Bool × Bool) → Bool × Bool := fun ω ↦ ((ω v).1, (ω v).2.1)
  let V : (Assignment m → Bool × Bool × Bool) → Bool := fun ω ↦ S_hat ω v
  let Z : (Assignment m → Bool × Bool × Bool) → Bool := fun ω ↦ (ω v).2.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hpr0 : p_r = 0
  · subst hpr0; have hps0 : p_s = 0 := by linarith
    have hpq0 : p_q = 0 := by linarith
    subst hps0; subst hpq0; simp only [sub_self, logicalSemanticEntropy_zero_left]
    exact div_nonneg (InformationTheory.condMutualInfoRVReal_nonneg md md md) hlog2.le
  · have hpr_pos : 0 < p_r := lt_of_le_of_ne (hs.trans (hsq.trans hqr)) (Ne.symm hpr0)
    rw [InformationTheory.condMutualInfoRVReal_comm md md md,
      InformationTheory.condMutualInfoRVReal_eq_cond_sub md md md]
    let X : (Assignment m → Bool × Bool × Bool) → (Bool × Bool) × Bool × Bool :=
      fun ω ↦ (U ω, V ω, Z ω)
    let p3 : (Bool × Bool) × Bool × Bool → ℝ := fun t ↦ P.real {ω | X ω = t}
    have hsum_X : ∀ S : Finset ((Bool × Bool) × Bool × Bool),
        P.real {ω | X ω ∈ S} = ∑ t ∈ S, p3 t := measureReal_preimage_eq_sum P X
    have hp3_zero : ∀ sq : Bool × Bool, ∀ sh r : Bool,
        ¬ ((sq.1 = true → sq.2 = true) ∧ (sq.2 = true → r = true) ∧
           (sq.1 = true → sh = true) ∧ (sh = true → r = true → sq.2 = true)) →
        p3 (sq, sh, r) = 0 := fun sq sh r hnot ↦ by
      dsimp [p3]; rw [toMeasure_real_eq_sum]; exact Finset.sum_eq_zero fun ω _ ↦ by
        by_cases hmem : ω ∈ {ω | X ω = (sq, sh, r)}
        · have hnot_supp : ω ∉ μ_assign.support := fun hω ↦ by
            have hω' : ω ∈ (iidAssignPMF m p_s p_q p_r hs hsq hqr hr).support := hω
            rw [iidAssignPMF_def, PMF.support_pi] at hω'
            have hc := mem_support_localCellPMF_imp (hω' v (Set.mem_univ v))
            have heq : X ω = (sq, sh, r) := hmem; simp only [X, U, V, Z, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl, rfl⟩; exact hnot ⟨hc.1, hc.2, h_imp1 ω hω v, h_imp2 ω hω v⟩
          simp [hmem, (μ_assign.apply_eq_zero_iff ω).mpr hnot_supp]
        · simp [hmem]
    have hz0 : p3 ((true, true), false, true) = 0 ∧ p3 ((true, false), true, true) = 0 ∧
        p3 ((true, false), false, true) = 0 ∧ p3 ((false, false), true, true) = 0 :=
      ⟨hp3_zero _ _ _ (by decide), hp3_zero _ _ _ (by decide),
       hp3_zero _ _ _ (by decide), hp3_zero _ _ _ (by decide)⟩
    have hf0 : ∀ sh, p3 ((true, true), sh, false) = 0 ∧ p3 ((true, false), sh, false) = 0 ∧
        p3 ((false, true), sh, false) = 0 := fun sh ↦ by
      cases sh <;> exact ⟨hp3_zero _ _ _ (by decide), hp3_zero _ _ _ (by decide),
        hp3_zero _ _ _ (by decide)⟩
    have hUZ_eq : ∀ sq r, P.real {ω | U ω = sq ∧ Z ω = r} = p3 (sq, true, r) + p3 (sq, false, r) :=
      fun sq r ↦ by
        rw [show {ω | U ω = sq ∧ Z ω = r} = {ω | X ω ∈ ({(sq, true, r), (sq, false, r)} : Finset _)}
            from Set.ext fun ω ↦ by cases hV : V ω <;> simp [X, Prod.ext_iff, hV],
          hsum_X, Finset.sum_pair (by simp)]
    have hVZ_eq : ∀ sh r, P.real {ω | V ω = sh ∧ Z ω = r} = p3 ((true, true), sh, r) +
        p3 ((true, false), sh, r) + p3 ((false, true), sh, r) + p3 ((false, false), sh, r) :=
      fun sh r ↦ by
        rw [show {ω | V ω = sh ∧ Z ω = r} = {ω | X ω ∈ ({((true, true), sh, r),
            ((true, false), sh, r), ((false, true), sh, r), ((false, false), sh, r)} : Finset _)}
          from Set.ext fun ω ↦ by
            simp only [mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, X, U, Prod.mk.injEq]
            cases (ω v).1 <;> cases (ω v).2.1 <;> simp, hsum_X]; simp [p3]; ring
    have hZ_eq : ∀ r, P.real {ω | Z ω = r} =
        P.real {ω | V ω = true ∧ Z ω = r} + P.real {ω | V ω = false ∧ Z ω = r} := fun r ↦ by
      rw [show {ω | Z ω = r} = {ω | V ω = true ∧ Z ω = r} ∪ {ω | V ω = false ∧ Z ω = r} from
          Set.ext fun ω ↦ by simp only [mem_ofPred_eq, Set.mem_union]; cases hV : V ω <;> simp,
        measureReal_union (Set.disjoint_left.mpr fun ω h1 h2 ↦ by
          have e1 : V ω = true := h1.1; have e2 : V ω = false := h2.1
          rw [e1] at e2; cases e2) MeasurableSet.of_discrete]
    have hcoord_UZ : ∀ sq r, P.real {ω | U ω = sq ∧ Z ω = r} =
        localCellWeight p_s p_q p_r (sq.1, sq.2, r) := fun sq r ↦ by
      rw [show {ω | U ω = sq ∧ Z ω = r} = {ω | ω v ∈ ({(sq.1, sq.2, r)} : Finset _)} from
        Set.ext fun ω ↦ by simp [U, Z, Prod.ext_iff, and_assoc], iidAssignPMF_measureReal_coord]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      rcases sq with ⟨_ | _, _ | _⟩ <;> rcases r with _ | _ <;> simp [localCellWeight]
    let a₂ := p3 ((false, true), true, true); let b₂ := p3 ((false, true), false, true)
    have ha_nn : 0 ≤ a₂ := measureReal_nonneg; have hb_nn : 0 ≤ b₂ := measureReal_nonneg
    have h_ttt : p3 ((true, true), true, true) = p_s :=
      by simpa [hcoord_UZ, hz0, localCellWeight] using (hUZ_eq (true, true) true).symm
    have h_ff_f : p3 ((false, false), false, true) = p_r - p_q :=
      by simpa [hcoord_UZ, hz0, localCellWeight] using (hUZ_eq (false, false) true).symm
    have hab₂ : a₂ + b₂ = p_q - p_s :=
      by simpa [hcoord_UZ, localCellWeight, a₂, b₂] using (hUZ_eq (false, true) true).symm
    have hVZ_t : P.real {ω | V ω = true ∧ Z ω = true} = p_s + a₂ :=
      by rw [hVZ_eq, h_ttt, hz0.2.1, hz0.2.2.2]; dsimp [a₂]; ring
    have hVZ_f : P.real {ω | V ω = false ∧ Z ω = true} = b₂ + (p_r - p_q) :=
      by rw [hVZ_eq, hz0.1, hz0.2.2.1, h_ff_f]; dsimp [b₂]; ring
    have hVZ_false : ∀ sh, P.real {ω | V ω = sh ∧ Z ω = false} = p3 ((false, false), sh, false) :=
      fun sh ↦ by rw [hVZ_eq, (hf0 sh).1, (hf0 sh).2.1, (hf0 sh).2.2]; ring
    let tail := p3 ((false, false), true, false) *
        Real.log (P.real {ω | Z ω = false} / p3 ((false, false), true, false)) +
      p3 ((false, false), false, false) *
        Real.log (P.real {ω | Z ω = false} / p3 ((false, false), false, false))
    have hpr_sum : (p_s + a₂) + (b₂ + (p_r - p_q)) = p_r := by linarith
    have hterm1 : InformationTheory.condEntropyRVReal V Z P =
        p_r * Real.binEntropy ((p_s + a₂) / p_r) + tail := by
      rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def,
        Fintype.sum_bool]
      simp_rw [Fintype.sum_bool, map_measureReal_singleton P _ Measurable.of_discrete,
        map_snd_measureReal_singleton P _ Measurable.of_discrete,
        show ∀ sh r, {ω | (V ω, Z ω) = (sh, r)} = {ω | V ω = sh ∧ Z ω = r} from
          fun _ _ ↦ Set.ext fun _ ↦ Prod.ext_iff]
      rw [hZ_eq true, hVZ_t, hVZ_f, hVZ_false true, hVZ_false false, hpr_sum]
      have hbin := mul_log_div_add_mul_log_div (add_nonneg hs ha_nn)
        (add_nonneg hb_nn (sub_nonneg.mpr hqr))
      rw [hpr_sum] at hbin; dsimp [tail]; linarith
    have hterm2 : InformationTheory.condEntropyRVReal V (fun ω ↦ (U ω, Z ω)) P =
        (p_q - p_s) * Real.binEntropy (a₂ / (p_q - p_s)) + tail := by
      rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool, map_measureReal_singleton P _ Measurable.of_discrete,
        map_snd_measureReal_singleton P _ Measurable.of_discrete,
        show ∀ sh sq r, {ω | (V ω, (U ω, Z ω)) = (sh, (sq, r))} = {ω | X ω = (sq, sh, r)} by
          intro sh sq r; ext ω; simp only [mem_ofPred_eq, X, Prod.mk.injEq]; tauto,
        show ∀ sq r, {ω | (U ω, Z ω) = (sq, r)} = {ω | U ω = sq ∧ Z ω = r} from
          fun _ _ ↦ Set.ext fun _ ↦ Prod.ext_iff,
        show ∀ t, P.real {ω | X ω = t} = p3 t from fun _ ↦ rfl]
      dsimp [tail]
      rw [h_ttt, h_ff_f, hcoord_UZ (true, true) true, hcoord_UZ (false, true) true,
        hcoord_UZ (false, false) true, hZ_eq false, hVZ_false true, hVZ_false false,
        hUZ_eq (false, false) false, hz0.1, hz0.2.1, hz0.2.2.1, hz0.2.2.2,
        (hf0 true).1, (hf0 false).1, (hf0 true).2.1, (hf0 false).2.1,
        (hf0 true).2.2, (hf0 false).2.2]
      simp only [localCellWeight, zero_mul, add_zero, zero_add, mul_log_self_div]
      have hbin := mul_log_div_add_mul_log_div ha_nn hb_nn
      rw [hab₂] at hbin; dsimp [a₂, b₂] at hbin ⊢; linarith
    by_cases hqp : p_q = p_s
    · subst hqp; have ha0 : a₂ = 0 := by linarith
      refine (binEntropy_convex_sub_ge_logicalSemanticEntropy (q := 0) hs le_rfl hqr hpr_pos
        le_rfl zero_le_one).trans_eq ?_
      rw [hterm1, hterm2, ha0]; simp; ring
    · have hqp_pos : 0 < p_q - p_s := sub_pos.mpr (lt_of_le_of_ne hsq (Ne.symm hqp))
      refine (binEntropy_convex_sub_ge_logicalSemanticEntropy hs hsq hqr hpr_pos
        (div_nonneg ha_nn hqp_pos.le) ((div_le_one hqp_pos).mpr (by linarith))).trans_eq ?_
      rw [hterm1, hterm2, mul_div_cancel₀ a₂ hqp_pos.ne']; field_simp [hpr_pos.ne', hlog2.ne']; ring

private theorem code_converse_lower_bound {m : ℕ} {p_s p_q p_r : ℝ}
    (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q) (hqr : p_q ≤ p_r) (hr : p_r ≤ 1)
    (μ : PMF (Formula m × Formula m × Formula m))
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidKernelPMF m p_s p_q p_r hs hsq hqr hr)
    (hcan : ∀ x ∈ μ.support, ∀ y ∈ μ.support, kernel x.2.2 = kernel y.2.2 → x.2.2 = y.2.2)
    (code : Formula m × Formula m × Formula m → List Bool)
    (out : Formula m × Formula m × Formula m → Formula m)
    (hpf : ∀ x ∈ μ.support, ∀ y ∈ μ.support,
      x.2.2 = y.2.2 → code x <+: code y → code x = code y)
    (hdec : ∀ x ∈ μ.support, ∀ y ∈ μ.support,
      x.2.2 = y.2.2 → code x = code y → out x = out y)
    (hcorr : ∀ x ∈ μ.support, PropositionalLogic.Entails x.1 (out x) ∧
      PropositionalLogic.Entails (.and (out x) x.2.2) x.2.1)
    (hsumm : Summable (fun x ↦ (μ x).toReal * ((code x).length : ℝ))) :
    logicalSemanticEntropy p_s (p_r - p_q) ≤
      (∑' x, (μ x).toReal * ((code x).length : ℝ)) / (2 : ℝ) ^ m := by
  classical
  let Ω := Assignment m → Bool × Bool × Bool
  let μ_assign : PMF Ω := iidAssignPMF m p_s p_q p_r hs hsq hqr hr
  let P : Measure Ω := μ_assign.toMeasure
  have hmap_assign : μ.map formulaToAssign = μ_assign := map_formulaToAssign_eq_of_map_kernel_eq hμ
  have hex_rep : ∀ ω ∈ μ_assign.support,
      ∃ n, ∃ x ∈ μ.support, formulaToAssign x = ω ∧ (code x).length = n := fun ω hω ↦
    let ⟨x, hx, hfx⟩ := (PMF.mem_support_map_iff _ _ _).mp (hmap_assign ▸ hω); ⟨_, x, hx, hfx, rfl⟩
  let minLen : Ω → ℕ := fun ω ↦ if h : ω ∈ μ_assign.support then Nat.find (hex_rep ω h) else 0
  let rep : ∀ ω, ω ∈ μ_assign.support → Formula m × Formula m × Formula m :=
    fun ω h ↦ Classical.choose (Nat.find_spec (hex_rep ω h))
  have hrep_spec := fun ω (h : ω ∈ μ_assign.support) ↦
    let hs' := Classical.choose_spec (Nat.find_spec (hex_rep ω h))
    (⟨hs'.1, hs'.2.1, by dsimp [minLen]; rw [dite_eq_left h]; exact hs'.2.2⟩ :
      rep ω h ∈ μ.support ∧ formulaToAssign (rep ω h) = ω ∧ (code (rep ω h)).length = minLen ω)
  have hmin_le : ∀ x ∈ μ.support, minLen (formulaToAssign x) ≤ (code x).length := fun x hx ↦ by
    have hω : formulaToAssign x ∈ μ_assign.support :=
      hmap_assign ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩
    dsimp [minLen]; rw [dite_eq_left hω]; exact Nat.find_min' (hex_rep _ hω) ⟨x, hx, rfl, rfl⟩
  have hsumm_min : Summable (fun x ↦ (μ x).toReal * (minLen (formulaToAssign x) : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
      (fun x ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (Finset.le_sup (Finset.mem_univ _))) ENNReal.toReal_nonneg)
      ((ENNReal.summable_toReal μ.tsum_coe_ne_top).mul_right ((Finset.univ.sup minLen : ℕ) : ℝ))
  have hstep1 : ∑ ω : Ω, (μ_assign ω).toReal * (minLen ω : ℝ) ≤
      ∑' x, (μ x).toReal * ((code x).length : ℝ) := by
    refine (?_ : ∑ ω : Ω, (μ_assign ω).toReal * (minLen ω : ℝ) ≤
        ∑' x, (μ x).toReal * (minLen (formulaToAssign x) : ℝ)).trans
      (hsumm_min.tsum_le_tsum (fun x ↦ ?_) hsumm)
    · rw [← (hsumm_min.hasSum.tsum_fiberwise formulaToAssign).tsum_eq, tsum_fintype]
      refine le_of_eq (Finset.sum_congr rfl fun ω _ ↦ ?_)
      rw [tsum_subtype (formulaToAssign ⁻¹' {ω})
        (fun x ↦ (μ x).toReal * (minLen (formulaToAssign x) : ℝ))]
      simp_rw [Set.indicator_apply, show ∀ x,
          (if x ∈ formulaToAssign ⁻¹' {ω} then (μ x).toReal * (minLen (formulaToAssign x) : ℝ)
            else 0) = (if formulaToAssign x = ω then (μ x).toReal else 0) * (minLen ω : ℝ) from
        fun x ↦ by by_cases hx : formulaToAssign x = ω <;> simp [hx], tsum_mul_right,
        ← hmap_assign, PMF.map_apply]
      rw [ENNReal.tsum_toReal_eq (fun x ↦ by
        split_ifs <;> [exact μ.apply_ne_top x; exact ENNReal.zero_ne_top])]
      refine (congrArg (· * (minLen ω : ℝ)) (tsum_congr fun x ↦ ?_)).symm
      by_cases hx : formulaToAssign x = ω
      · simp [hx]
      · rw [ite_eq_right (fun h ↦ False.elim (hx h)),
          ite_eq_right (fun h ↦ False.elim (hx h.symm))]; simp
    · by_cases hx : x ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmin_le x hx)) ENNReal.toReal_nonneg
      · simp [(μ.apply_eq_zero_iff x).mpr hx]
  let W : Ω → List Bool := fun ω ↦ if h : ω ∈ μ_assign.support then code (rep ω h) else []
  let R_var : Ω → (Assignment m → Bool) := fun ω v ↦ (ω v).2.2
  have hker_eq_of_R := fun ω₁ (h₁ : ω₁ ∈ μ_assign.support) ω₂ (h₂ : ω₂ ∈ μ_assign.support)
    (hR : R_var ω₁ = R_var ω₂) ↦ hcan _ (hrep_spec ω₁ h₁).1 _ (hrep_spec ω₂ h₂).1
      (Finset.ext fun v ↦ by
        have hv : ∀ ω (h : ω ∈ μ_assign.support), v ∈ kernel (rep ω h).2.2 ↔ (ω v).2.2 = true :=
          fun ω h ↦ by rw [mem_kernel_iff]; change (formulaToAssign (rep ω h) v).2.2 = true ↔ _
                       rw [(hrep_spec ω h).2.1]
        rw [hv ω₁ h₁, hv ω₂ h₂]; exact iff_of_eq (congrArg (· = true) (congrFun hR v)))
  have hW_pf : ∀ ω₁ ∈ μ_assign.support, ∀ ω₂ ∈ μ_assign.support,
      R_var ω₁ = R_var ω₂ → W ω₁ <+: W ω₂ → W ω₁ = W ω₂ := fun ω₁ h₁ ω₂ h₂ hR hpref ↦ by
    dsimp [W] at hpref ⊢; rw [dite_eq_left h₁, dite_eq_left h₂] at hpref ⊢
    exact hpf _ (hrep_spec ω₁ h₁).1 _ (hrep_spec ω₂ h₂).1 (hker_eq_of_R ω₁ h₁ ω₂ h₂ hR) hpref
  let N := (Finset.univ.image W).card
  let eW : ↥(Finset.univ.image W) ≃ Fin N := (Finset.univ.image W).equivFin
  let W_fin : Ω → Fin N := fun ω ↦ eW ⟨W ω, Finset.mem_image_of_mem W (Finset.mem_univ ω)⟩
  have hstep2 : InformationTheory.condEntropyRVReal W_fin R_var P / Real.log 2 ≤
      ∑ ω : Ω, (μ_assign ω).toReal * (minLen ω : ℝ) := by
    refine (condEntropyRVReal_le_expected_length_of_prefixFree μ_assign R_var W hW_pf).trans_eq
      (Finset.sum_congr rfl fun ω _ ↦ ?_)
    by_cases hω : ω ∈ μ_assign.support
    · dsimp [W]; rw [dite_eq_left hω, (hrep_spec ω hω).2.2]
    · simp [(μ_assign.apply_eq_zero_iff ω).mpr hω]
  let U_var : Ω → (Assignment m → Bool × Bool) := fun ω v ↦ ((ω v).1, (ω v).2.1)
  let decodeFromWR : Fin N → (Assignment m → Bool) → (Assignment m → Bool) := fun k r_val ↦
    if h : ∃ ω ∈ μ_assign.support, W_fin ω = k ∧ R_var ω = r_val then
      fun v ↦ PropositionalLogic.eval v (out (rep (Classical.choose h) (Classical.choose_spec h).1))
    else fun _ ↦ false
  let S_hat : Ω → (Assignment m → Bool) := fun ω ↦ decodeFromWR (W_fin ω) (R_var ω)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep34 : InformationTheory.condMutualInfoRVReal U_var S_hat R_var P ≤
      InformationTheory.condEntropyRVReal W_fin R_var P := by
    have hdpi := InformationTheory.condEntropyRVReal_le_comp_right (U := U_var)
      (V := fun ω ↦ (W_fin ω, R_var ω)) (P := P) md md
      (h := fun p : Fin N × (Assignment m → Bool) ↦ (decodeFromWR p.1 p.2, p.2))
      Measurable.of_discrete
    change _ ≤ InformationTheory.condEntropyRVReal U_var (fun ω ↦ (S_hat ω, R_var ω)) P at hdpi
    have hcomm : InformationTheory.condMutualInfoRVReal U_var W_fin R_var P =
        InformationTheory.condMutualInfoRVReal W_fin U_var R_var P :=
      InformationTheory.condMutualInfoRVReal_comm md md md
    rw [InformationTheory.condMutualInfoRVReal_eq_cond_sub md md md] at hcomm ⊢
    rw [InformationTheory.condMutualInfoRVReal_eq_cond_sub md md md] at hcomm
    linarith [InformationTheory.condEntropyRVReal_nonneg W_fin (fun ω ↦ (U_var ω, R_var ω)) P]
  have hS_hat_eval : ∀ ω (hω : ω ∈ μ_assign.support) (v : Assignment m),
      S_hat ω v = PropositionalLogic.eval v (out (rep ω hω)) := fun ω hω v ↦ by
    have hex : ∃ ω' ∈ μ_assign.support, W_fin ω' = W_fin ω ∧ R_var ω' = R_var ω := ⟨ω, hω, rfl, rfl⟩
    dsimp [S_hat, decodeFromWR]; rw [dite_eq_left hex]
    let ω₀ := Classical.choose hex; have hω₀ := (Classical.choose_spec hex).1
    have hW_eq : W (Classical.choose hex) = W ω := by
      simpa [W_fin] using congrArg (fun k ↦ (eW.symm k).1) (Classical.choose_spec hex).2.1
    dsimp [W] at hW_eq; rw [dite_eq_left hω₀, dite_eq_left hω] at hW_eq
    rw [hdec _ (hrep_spec ω₀ hω₀).1 _ (hrep_spec ω hω).1
      (hker_eq_of_R ω₀ hω₀ ω hω (Classical.choose_spec hex).2.2) hW_eq]
  have h_imp1 : ∀ ω ∈ μ_assign.support, ∀ v : Assignment m, (ω v).1 = true → S_hat ω v = true :=
    fun ω hω v hs_t ↦ (hS_hat_eval ω hω v).trans
      ((PropositionalLogic.entails_iff_eval.mp (hcorr _ (hrep_spec ω hω).1).1) v (by
        change (formulaToAssign (rep ω hω) v).1 = true; rw [(hrep_spec ω hω).2.1]; exact hs_t))
  have h_imp2 : ∀ ω ∈ μ_assign.support, ∀ v : Assignment m,
      S_hat ω v = true → (ω v).2.2 = true → (ω v).2.1 = true := fun ω hω v hsh hr_t ↦ by
    have hq := (PropositionalLogic.entails_iff_eval.mp (hcorr _ (hrep_spec ω hω).1).2) v (by
      simp only [PropositionalLogic.eval_and, Bool.and_eq_true, ← hS_hat_eval ω hω v, hsh, true_and]
      change (formulaToAssign (rep ω hω) v).2.2 = true; rw [(hrep_spec ω hω).2.1]; exact hr_t)
    change (formulaToAssign (rep ω hω) v).2.1 = true at hq; rwa [(hrep_spec ω hω).2.1] at hq
  have hcoord_sum : (2 : ℝ) ^ m * logicalSemanticEntropy p_s (p_r - p_q) ≤
      InformationTheory.condMutualInfoRVReal U_var S_hat R_var P / Real.log 2 := by
    have hle_sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦
      coord_condMutualInfoRVReal_ge_logicalSemanticEntropy m
        p_s p_q p_r hs hsq hqr hr S_hat h_imp1 h_imp2 v
    rw [Finset.sum_const, Finset.card_univ, card_assignment_iid m, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← Finset.sum_div] at hle_sum
    exact hle_sum.trans (div_le_div_of_nonneg_right
      (condMutualInfoRVReal_pi_superadditive (ι := Assignment m)
        (localCellPMF p_s p_q p_r hs hsq hqr hr) (fun c ↦ (c.1, c.2.1)) (fun c ↦ c.2.2) S_hat)
      hlog2.le)
  exact (le_div_iff₀' (by positivity)).mpr
    (hcoord_sum.trans ((div_le_div_of_nonneg_right hstep34 hlog2.le).trans (hstep2.trans hstep1)))

/-- **Case 1 Information-Theoretic Converse**: for `μ` over `(S, Q, R)` pushing forward to
`iidKernelPMF m p_s p_q p_r` with canonical receiver formulas on `μ.support`, any prefix-free,
weakly correct one-way protocol `(f, g)` requires normalized length `≥ Λ(p_s, p_r - p_q)`. -/
theorem knownReceiver_converse {m : ℕ} {p_s p_q p_r : ℝ}
    (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q) (hqr : p_q ≤ p_r) (hr : p_r ≤ 1)
    (μ : PMF (Formula m × Formula m × Formula m))
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidKernelPMF m p_s p_q p_r hs hsq hqr hr)
    (hcan : ∀ x ∈ μ.support, ∀ y ∈ μ.support, kernel x.2.2 = kernel y.2.2 → x.2.2 = y.2.2)
    (f : Formula m → Formula m → Formula m → List Bool)
    (g : Formula m → List Bool → Formula m) (hpf : IsOneWayPrefixFree m f μ.support)
    (hcorr : ∀ x ∈ μ.support, IsOneWayWeakCorrect m f g x.1 x.2.1 x.2.2)
    (hsumm : Summable (fun x ↦ (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ))) :
    logicalSemanticEntropy p_s (p_r - p_q) ≤
      (∑' x, (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ)) / (2 : ℝ) ^ m :=
  code_converse_lower_bound hs hsq hqr hr μ hμ hcan
    (fun x ↦ f x.2.1 x.1 x.2.2) (fun x ↦ g x.2.2 (f x.2.1 x.1 x.2.2))
    (fun x hx y hy hr_eq hpref ↦ hpf x.2.2 (f x.2.1 x.1 x.2.2) ⟨x.1, x.2.1, hx, rfl⟩
      (f y.2.1 y.1 y.2.2) ⟨y.1, y.2.1, by simpa [hr_eq] using hy, by rw [hr_eq]⟩ hpref)
    (fun _ _ _ _ hr_eq hcode ↦ by rw [hcode, hr_eq]) hcorr hsumm

/-- **Case 1 Converse under Strong One-Way Correctness**. -/
theorem knownReceiver_converse_of_strong {m : ℕ} {p_s p_q p_r : ℝ}
    (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q) (hqr : p_q ≤ p_r) (hr : p_r ≤ 1)
    (μ : PMF (Formula m × Formula m × Formula m))
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidKernelPMF m p_s p_q p_r hs hsq hqr hr)
    (hcan : ∀ x ∈ μ.support, ∀ y ∈ μ.support, kernel x.2.2 = kernel y.2.2 → x.2.2 = y.2.2)
    (f : Formula m → Formula m → Formula m → List Bool) (g : Formula m → List Bool → Formula m)
    (hpf : IsOneWayPrefixFree m f μ.support)
    (hcorr : ∀ x ∈ μ.support, IsOneWayCorrect m f g x.1 x.2.1 x.2.2)
    (hsumm : Summable (fun x ↦ (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ))) :
    logicalSemanticEntropy p_s (p_r - p_q) ≤
      (∑' x, (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ)) / (2 : ℝ) ^ m :=
  knownReceiver_converse hs hsq hqr hr μ hμ hcan f g hpf (fun x hx ↦ (hcorr x hx).toWeak) hsumm

/-- **Case 1 Converse when `Q = S` (`p_q = p_s`)**: lower bound `Λ(p_s, p_r - p_s)`. -/
theorem knownReceiver_converse_self {m : ℕ} {p_s p_r : ℝ}
    (hs : 0 ≤ p_s) (hsr : p_s ≤ p_r) (hr : p_r ≤ 1)
    (μ : PMF (Formula m × Formula m × Formula m))
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidKernelPMF m p_s p_s p_r hs le_rfl hsr hr)
    (hcan : ∀ x ∈ μ.support, ∀ y ∈ μ.support, kernel x.2.2 = kernel y.2.2 → x.2.2 = y.2.2)
    (f : Formula m → Formula m → Formula m → List Bool) (g : Formula m → List Bool → Formula m)
    (hpf : IsOneWayPrefixFree m f μ.support)
    (hcorr : ∀ x ∈ μ.support, IsOneWayWeakCorrect m f g x.1 x.2.1 x.2.2)
    (hsumm : Summable (fun x ↦ (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ))) :
    logicalSemanticEntropy p_s (p_r - p_s) ≤
      (∑' x, (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ)) / (2 : ℝ) ^ m :=
  knownReceiver_converse hs le_rfl hsr hr μ hμ hcan f g hpf hcorr hsumm

private lemma concatPrefix_eq_of_fullTranscript_eq {m K : ℕ} (P : InteractiveProtocol m K)
    {s₁ q₁ r₁ s₂ q₂ r₂ : Formula m}
    (hft : P.fullTranscript s₁ q₁ r₁ = P.fullTranscript s₂ q₂ r₂) :
    ∀ k (hk : k ≤ K), P.concatPrefix s₁ q₁ r₁ k hk = P.concatPrefix s₂ q₂ r₂ k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [InteractiveProtocol.concatPrefix]
    rw [concatPrefix_eq_of_fullTranscript_eq P hft k (Nat.le_of_succ_le hk), congrFun hft ⟨k, hk⟩]

/-- Any `K`-round interactive protocol with `IsInteractivePrefixFree P supp` is simulated by a
one-way protocol `(f, g)` having identical bit lengths `P.totalBits` and outputs on `supp`. -/
theorem interactive_to_oneWay_simulation {m K : ℕ} (P : InteractiveProtocol m K)
    (supp : Set (Formula m × Formula m × Formula m))
    (hpf : IsInteractivePrefixFree P supp) :
    ∃ (f : Formula m → Formula m → Formula m → List Bool)
      (g : Formula m → List Bool → Formula m),
      IsOneWayPrefixFree m f supp ∧
        (∀ x ∈ supp, (f x.2.1 x.1 x.2.2).length = P.totalBits x.1 x.2.1 x.2.2) ∧
        (∀ x ∈ supp, g x.2.2 (f x.2.1 x.1 x.2.2) = P.output x.1 x.2.1 x.2.2) ∧
        (∀ x ∈ supp,
          IsOneWayWeakCorrect m f g x.1 x.2.1 x.2.2 ↔
            IsInteractiveWeakCorrect P x.1 x.2.1 x.2.2) := by
  classical
  let f : Formula m → Formula m → Formula m → List Bool := fun q s r ↦ P.concatTranscript s q r
  let g : Formula m → List Bool → Formula m := fun r w ↦
    if h : ∃ s q, (s, q, r) ∈ supp ∧ P.concatTranscript s q r = w then
      P.output (Classical.choose h) (Classical.choose (Classical.choose_spec h)) r
    else .bot
  have hout : ∀ x ∈ supp, g x.2.2 (f x.2.1 x.1 x.2.2) = P.output x.1 x.2.1 x.2.2 := fun x hx ↦ by
    have hex : ∃ s q, (s, q, x.2.2) ∈ supp ∧ P.concatTranscript s q x.2.2 = f x.2.1 x.1 x.2.2 :=
      ⟨x.1, x.2.1, hx, rfl⟩
    dsimp [g]; rw [dite_eq_left hex, InteractiveProtocol.output_def, InteractiveProtocol.output_def,
      P.fullTranscript_eq_of_concatTranscript_prefix hpf
        (Classical.choose_spec (Classical.choose_spec hex)).1 hx
        (by rw [(Classical.choose_spec (Classical.choose_spec hex)).2])]
  exact ⟨f, g, fun r w₁ ⟨s₁, q₁, h₁, hw₁⟩ w₂ ⟨s₂, q₂, h₂, hw₂⟩ hpref ↦ by
      dsimp [f] at hw₁ hw₂; rw [← hw₁, ← hw₂] at hpref ⊢
      exact concatPrefix_eq_of_fullTranscript_eq P
        (P.fullTranscript_eq_of_concatTranscript_prefix hpf h₁ h₂ hpref) K le_rfl,
    fun x _ ↦ P.concatTranscript_length x.1 x.2.1 x.2.2, hout,
    fun x hx ↦ by rw [isOneWayWeakCorrect_def, isInteractiveWeakCorrect_def, hout x hx]⟩

/-- **Case 2 Interactive Converse**: any `K`-round interactive protocol `P` satisfying
`IsInteractivePrefixFree P μ.support` and `IsInteractiveWeakCorrect` on `μ.support` requires
normalized expected total bits `≥ Λ(p_s, p_r - p_q)`. -/
theorem unknownReceiver_converse {m K : ℕ} {p_s p_q p_r : ℝ}
    (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q) (hqr : p_q ≤ p_r) (hr : p_r ≤ 1)
    (μ : PMF (Formula m × Formula m × Formula m))
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidKernelPMF m p_s p_q p_r hs hsq hqr hr)
    (hcan : ∀ x ∈ μ.support, ∀ y ∈ μ.support, kernel x.2.2 = kernel y.2.2 → x.2.2 = y.2.2)
    (P : InteractiveProtocol m K) (hpf : IsInteractivePrefixFree P μ.support)
    (hcorr : ∀ x ∈ μ.support, IsInteractiveWeakCorrect P x.1 x.2.1 x.2.2)
    (hsumm : Summable (fun x ↦ (μ x).toReal * (P.totalBits x.1 x.2.1 x.2.2 : ℝ))) :
    logicalSemanticEntropy p_s (p_r - p_q) ≤
      (∑' x, (μ x).toReal * (P.totalBits x.1 x.2.1 x.2.2 : ℝ)) / (2 : ℝ) ^ m := by
  obtain ⟨f, g, hf_pf, hf_len, _, hf_corr⟩ := interactive_to_oneWay_simulation P μ.support hpf
  have hlen : (fun x : Formula m × Formula m × Formula m ↦
      (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ)) =
      fun x ↦ (μ x).toReal * (P.totalBits x.1 x.2.1 x.2.2 : ℝ) := funext fun x ↦ by
    by_cases hx : x ∈ μ.support; · rw [hf_len x hx]
    · simp [(μ.apply_eq_zero_iff x).mpr hx]
  simpa only [hlen] using knownReceiver_converse hs hsq hqr hr μ hμ hcan f g hf_pf
    (fun x hx ↦ (hf_corr x hx).mpr (hcorr x hx)) (hlen ▸ hsumm)

/-- **Case 2 Interactive Converse under Strong Interactive Correctness**. -/
theorem unknownReceiver_converse_of_strong {m K : ℕ} {p_s p_q p_r : ℝ}
    (hs : 0 ≤ p_s) (hsq : p_s ≤ p_q) (hqr : p_q ≤ p_r) (hr : p_r ≤ 1)
    (μ : PMF (Formula m × Formula m × Formula m))
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidKernelPMF m p_s p_q p_r hs hsq hqr hr)
    (hcan : ∀ x ∈ μ.support, ∀ y ∈ μ.support, kernel x.2.2 = kernel y.2.2 → x.2.2 = y.2.2)
    (P : InteractiveProtocol m K) (hpf : IsInteractivePrefixFree P μ.support)
    (hcorr : ∀ x ∈ μ.support, IsInteractiveCorrect P x.1 x.2.1 x.2.2)
    (hsumm : Summable (fun x ↦ (μ x).toReal * (P.totalBits x.1 x.2.1 x.2.2 : ℝ))) :
    logicalSemanticEntropy p_s (p_r - p_q) ≤
      (∑' x, (μ x).toReal * (P.totalBits x.1 x.2.1 x.2.2 : ℝ)) / (2 : ℝ) ^ m :=
  unknownReceiver_converse hs hsq hqr hr μ hμ hcan P hpf (fun x hx ↦ (hcorr x hx).toWeak) hsumm

/-- **Case 2 Interactive Converse when `Q = S` (`p_q = p_s`)**: lower bound `Λ(p_s, p_r - p_s)`. -/
theorem unknownReceiver_converse_self {m K : ℕ} {p_s p_r : ℝ}
    (hs : 0 ≤ p_s) (hsr : p_s ≤ p_r) (hr : p_r ≤ 1)
    (μ : PMF (Formula m × Formula m × Formula m))
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidKernelPMF m p_s p_s p_r hs le_rfl hsr hr)
    (hcan : ∀ x ∈ μ.support, ∀ y ∈ μ.support, kernel x.2.2 = kernel y.2.2 → x.2.2 = y.2.2)
    (P : InteractiveProtocol m K) (hpf : IsInteractivePrefixFree P μ.support)
    (hcorr : ∀ x ∈ μ.support, IsInteractiveWeakCorrect P x.1 x.2.1 x.2.2)
    (hsumm : Summable (fun x ↦ (μ x).toReal * (P.totalBits x.1 x.2.1 x.2.2 : ℝ))) :
    logicalSemanticEntropy p_s (p_r - p_s) ≤
      (∑' x, (μ x).toReal * (P.totalBits x.1 x.2.1 x.2.2 : ℝ)) / (2 : ℝ) ^ m :=
  unknownReceiver_converse hs le_rfl hsr hr μ hμ hcan P hpf hcorr hsumm

end ConverseBounds

/-! ### Misinformation Converse and Paper Corollaries -/

section MisinformationAndCorollaries

/-- I.i.d. misinformation kernel distribution (`K_s = K_q` and `K_s ∩ K_r = ∅`). -/
noncomputable def iidMisinfoKernelPMF (m : ℕ) (p_s p_r : ℝ) (hs : 0 ≤ p_s) (hr : 0 ≤ p_r)
    (hsum : p_s + p_r ≤ 1) :
    PMF (Finset (Assignment m) × Finset (Assignment m) × Finset (Assignment m)) :=
  (iidKernelPMF m p_s p_s (1 - p_r) hs le_rfl (by linarith) (by linarith)).map
    fun K ↦ (K.1, K.2.1, K.2.2ᶜ)

/-- Definitional unfolding of `iidMisinfoKernelPMF`. -/
lemma iidMisinfoKernelPMF_def (m : ℕ) (p_s p_r : ℝ) (hs : 0 ≤ p_s) (hr : 0 ≤ p_r)
    (hsum : p_s + p_r ≤ 1) : iidMisinfoKernelPMF m p_s p_r hs hr hsum =
    (iidKernelPMF m p_s p_s (1 - p_r) hs le_rfl (by linarith) (by linarith)).map
      fun K ↦ (K.1, K.2.1, K.2.2ᶜ) := rfl

/-- Canonical i.i.d. misinformation formula distribution (negating `R` via `.neg`). -/
noncomputable def iidMisinfoFormulaPMF (m : ℕ) (p_s p_r : ℝ) (hs : 0 ≤ p_s) (hr : 0 ≤ p_r)
    (hsum : p_s + p_r ≤ 1) : PMF (Formula m × Formula m × Formula m) :=
  (iidFormulaPMF m p_s p_s (1 - p_r) hs le_rfl (by linarith) (by linarith)).map
    fun x ↦ (x.1, x.2.1, .neg x.2.2)

/-- Definitional unfolding of `iidMisinfoFormulaPMF`. -/
lemma iidMisinfoFormulaPMF_def (m : ℕ) (p_s p_r : ℝ) (hs : 0 ≤ p_s) (hr : 0 ≤ p_r)
    (hsum : p_s + p_r ≤ 1) : iidMisinfoFormulaPMF m p_s p_r hs hr hsum =
    (iidFormulaPMF m p_s p_s (1 - p_r) hs le_rfl (by linarith) (by linarith)).map
      fun x ↦ (x.1, x.2.1, .neg x.2.2) := rfl

private def unnegFormula {m : ℕ} : Formula m → Formula m | .neg φ => φ | φ => φ
private lemma unnegFormula_neg {m : ℕ} (φ : Formula m) : unnegFormula (.neg φ) = φ := rfl
private def negReceiver {m : ℕ} (x : Formula m × Formula m × Formula m) :
    Formula m × Formula m × Formula m := (x.1, x.2.1, .neg x.2.2)

private lemma negReceiver_injective {m : ℕ} : Function.Injective (negReceiver (m := m)) :=
  fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by cases h; rfl

private lemma map_negReceiver_kernel_eq {m : ℕ} {p_s p_r : ℝ}
    {hs : 0 ≤ p_s} {hr : 0 ≤ p_r} {hsum : p_s + p_r ≤ 1}
    {μ : PMF (Formula m × Formula m × Formula m)}
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidMisinfoKernelPMF m p_s p_r hs hr hsum) :
    (μ.map negReceiver).map (fun y ↦ (kernel y.1, kernel y.2.1, kernel y.2.2)) =
      iidKernelPMF m p_s p_s (1 - p_r) hs le_rfl (by linarith) (by linarith) := by
  rw [PMF.map_comp, show ((fun y : Formula m × Formula m × Formula m ↦
      (kernel y.1, kernel y.2.1, kernel y.2.2)) ∘ negReceiver) =
      (fun K ↦ (K.1, K.2.1, K.2.2ᶜ)) ∘ fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2) from
      funext fun x ↦ by simp [negReceiver, kernel_neg], ← PMF.map_comp, hμ,
    iidMisinfoKernelPMF_def, PMF.map_comp,
    show ((fun K : Finset (Assignment m) × Finset (Assignment m) × Finset (Assignment m) ↦
      (K.1, K.2.1, K.2.2ᶜ)) ∘ fun K ↦ (K.1, K.2.1, K.2.2ᶜ)) = id from
      funext fun ⟨_, _, _⟩ ↦ by simp, PMF.map_id]

private lemma summable_and_tsum_injective_map {α β : Type*} (μ : PMF α) (ι : α → β)
    (hinj : Function.Injective ι) (g : β → ℝ)
    (hsumm : Summable (fun a ↦ (μ a).toReal * g (ι a))) :
    Summable (fun b ↦ (μ.map ι b).toReal * g b) ∧
      ∑' b : β, (μ.map ι b).toReal * g b = ∑' a : α, (μ a).toReal * g (ι a) := by
  classical
  let f : β → ℝ := fun b ↦ (μ.map ι b).toReal * g b
  let e : α ≃ Set.range ι := Equiv.ofInjective ι hinj
  have hcomp_pt : ∀ a : α, f (ι a) = (μ a).toReal * g (ι a) := fun a ↦ by
    have ha : (μ.map ι) (ι a) = μ a := by
      rw [PMF.map_apply, tsum_eq_single a]; · simp
      · exact fun a' ha' ↦ ite_eq_right fun h ↦ ha' (hinj h).symm
    change (μ.map ι (ι a)).toReal * g (ι a) = _; rw [ha]
  have hind : (Set.range ι).indicator f = f := funext fun b ↦ by
    by_cases hb : b ∈ Set.range ι; · simp [hb]
    · have hb0 : (μ.map ι) b = 0 := by
        rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun a ↦ ite_eq_right fun h ↦ hb ⟨a, h.symm⟩
      rw [Set.indicator_of_notMem hb]; dsimp [f]; rw [hb0]; simp
  have hsub : Summable (fun x : Set.range ι ↦ f x.1) :=
    (e.summable_iff (f := fun x : Set.range ι ↦ f x.1)).mp (hsumm.congr fun a ↦ (hcomp_pt a).symm)
  exact ⟨by change Summable f; rw [← hind]; exact summable_subtype_iff_indicator.mp hsub,
    by change ∑' b : β, f b = _; rw [← hind, ← tsum_subtype (Set.range ι) f,
        ← e.tsum_eq (fun x : Set.range ι ↦ f x.1)]; exact tsum_congr hcomp_pt⟩

/-- For any distribution `μ` pushing forward to `iidMisinfoKernelPMF`, every triple in `μ.support`
has disjoint sender and receiver kernels (`S ∧ R ⊢ ⊥`), semantically equivalent sender and query
kernels (`kernel Q = kernel S`), and expected normalized kernel sizes `(p_s, p_s, p_r)`. -/
theorem disjoint_and_expectedNormKernelSize_of_map_misinfo_kernel_eq {m : ℕ} {p_s p_r : ℝ}
    {hs : 0 ≤ p_s} {hr : 0 ≤ p_r} {hsum : p_s + p_r ≤ 1}
    {μ : PMF (Formula m × Formula m × Formula m)}
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidMisinfoKernelPMF m p_s p_r hs hr hsum) :
    (∀ x ∈ μ.support, Disjoint (kernel x.1) (kernel x.2.2) ∧
      PropositionalLogic.Entails (.and x.1 x.2.2) .bot ∧ kernel x.2.1 = kernel x.1) ∧
      expectedNormKernelSize μ Prod.fst = p_s ∧
      expectedNormKernelSize μ (fun x ↦ x.2.1) = p_s ∧
      expectedNormKernelSize μ (fun x ↦ x.2.2) = p_r := by
  let μ' := μ.map negReceiver; have hμ' := map_negReceiver_kernel_eq hμ
  obtain ⟨hs_exp, hq_exp, hr'_exp⟩ := expectedNormKernelSize_of_map_kernel_eq hμ'
  have htsum_neg : ∀ g : Formula m × Formula m × Formula m → ℝ,
      Summable (fun x ↦ (μ x).toReal * g (negReceiver x)) →
      ∑' y, (μ' y).toReal * g y = ∑' x, (μ x).toReal * g (negReceiver x) := fun g hg ↦
    (summable_and_tsum_injective_map μ negReceiver negReceiver_injective g hg).2
  have hr_exp : expectedNormKernelSize μ (fun x ↦ x.2.2) = p_r := by
    have hterm : (fun x : Formula m × Formula m × Formula m ↦
        (μ x).toReal * normKernelSize (negReceiver x).2.2) =
        fun x ↦ (μ x).toReal - (μ x).toReal * normKernelSize x.2.2 :=
      funext fun x ↦ by dsimp [negReceiver]; rw [normKernelSize_neg]; ring
    have hs1 := ENNReal.summable_toReal μ.tsum_coe_ne_top
    have hs2 := summable_expectedNormKernelSize μ (fun x ↦ x.2.2)
    have hsum1 : expectedNormKernelSize μ' (fun y ↦ y.2.2) +
        expectedNormKernelSize μ (fun x ↦ x.2.2) = 1 := by
      rw [expectedNormKernelSize_def, expectedNormKernelSize_def, htsum_neg _ (hterm ▸ hs1.sub hs2),
        hterm, hs1.tsum_sub hs2, ← ENNReal.tsum_toReal_eq μ.apply_ne_top, μ.tsum_coe,
        ENNReal.toReal_one]
      exact sub_add_cancel 1 _
    linarith
  have hexp_eq : ∀ g : Formula m × Formula m × Formula m → Formula m,
      (∀ x, g (negReceiver x) = g x) → expectedNormKernelSize μ g = expectedNormKernelSize μ' g :=
    fun g hg ↦ by
      rw [expectedNormKernelSize_def, expectedNormKernelSize_def,
        htsum_neg _ (by simpa only [hg] using summable_expectedNormKernelSize μ g)]
      exact tsum_congr fun x ↦ by rw [hg]
  refine ⟨fun x hx ↦ ?_,
    (hexp_eq _ fun _ ↦ rfl).trans hs_exp, (hexp_eq _ fun _ ↦ rfl).trans hq_exp, hr_exp⟩
  have hx' : negReceiver x ∈ μ'.support := (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩
  have hent := entails_of_mem_support_of_map_kernel_eq hμ' hx'
  have hdisj : Disjoint (kernel x.1) (kernel x.2.2) := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
    Finset.mem_compl.mp ((by simpa [negReceiver, kernel_neg] using
      (entails_iff_kernel_subset _ _).mp (hent.1.trans hent.2) : kernel x.1 ⊆ (kernel x.2.2)ᶜ)
      hv1) hv2
  exact ⟨hdisj, (disjoint_kernel_iff_entails_and_bot x.1 x.2.2).mp hdisj,
    (semEquiv_of_mem_support_of_map_kernel_eq_self rfl hμ' hx').1⟩

/-- Non-vacuity witness: `iidMisinfoFormulaPMF` pushes forward to `iidMisinfoKernelPMF`, has
canonical receiver formulas, `S ∧ R ⊢ ⊥`, `x.2.1 = x.1`, and kernel sizes `(p_s, p_s, p_r)`. -/
theorem iidMisinfoFormulaPMF_inhabits_converse_hypotheses (m : ℕ) (p_s p_r : ℝ)
    (hs : 0 ≤ p_s) (hr : 0 ≤ p_r) (hsum : p_s + p_r ≤ 1) :
    let μ₀ := iidMisinfoFormulaPMF m p_s p_r hs hr hsum
    μ₀.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
        iidMisinfoKernelPMF m p_s p_r hs hr hsum ∧
      (∀ x ∈ μ₀.support, ∀ y ∈ μ₀.support, kernel x.2.2 = kernel y.2.2 → x.2.2 = y.2.2) ∧
      (∀ x ∈ μ₀.support, Disjoint (kernel x.1) (kernel x.2.2) ∧
        PropositionalLogic.Entails (.and x.1 x.2.2) .bot ∧ x.2.1 = x.1) ∧
      expectedNormKernelSize μ₀ Prod.fst = p_s ∧
      expectedNormKernelSize μ₀ (fun x ↦ x.2.1) = p_s ∧
      expectedNormKernelSize μ₀ (fun x ↦ x.2.2) = p_r := by
  dsimp only
  have hbase := iidFormulaPMF_inhabits_converse_hypotheses m p_s p_s (1 - p_r)
    hs le_rfl (by linarith) (by linarith)
  have hmap : (iidMisinfoFormulaPMF m p_s p_r hs hr hsum).map
      (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidMisinfoKernelPMF m p_s p_r hs hr hsum := by
    rw [iidMisinfoFormulaPMF_def, PMF.map_comp, iidMisinfoKernelPMF_def, ← hbase.1, PMF.map_comp]
    exact congrArg _ (funext fun x ↦ by simp [kernel_neg])
  obtain ⟨hdisj_all, hs_exp, hq_exp, hr_exp⟩ :=
    disjoint_and_expectedNormKernelSize_of_map_misinfo_kernel_eq hmap
  have hsupp : ∀ {x}, x ∈ (iidMisinfoFormulaPMF m p_s p_r hs hr hsum).support →
      ∃ x₀ ∈ (iidFormulaPMF m p_s p_s (1 - p_r) hs le_rfl (by linarith) (by linarith)).support,
        (x₀.1, x₀.2.1, .neg x₀.2.2) = x := (PMF.mem_support_map_iff _ _ _).mp
  refine ⟨hmap, fun x hx y hy hker ↦ ?_,
    fun x hx ↦ ⟨(hdisj_all x hx).1, (hdisj_all x hx).2.1, ?_⟩, hs_exp, hq_exp, hr_exp⟩
  · rcases hsupp hx with ⟨x₀, hx₀, rfl⟩; rcases hsupp hy with ⟨y₀, hy₀, rfl⟩
    simp only [kernel_neg, compl_inj_iff] at hker; simp only [hbase.2.1 x₀ hx₀ y₀ hy₀ hker]
  · rcases hsupp hx with ⟨x₀, hx₀, rfl⟩; exact hbase.2.2.2.1 rfl x₀ hx₀

/-- **Misinformation Converse** (weak correctness with negated receiver belief): for `μ` pushing
forward to `iidMisinfoKernelPMF m p_s p_r` with canonical receiver formulas on `μ.support`, any
prefix-free one-way protocol `(f, g)` requires normalized bit cost `≥ Λ(p_s, 1 - p_r - p_s)`. -/
theorem misinformation_converse_weak {m : ℕ} {p_s p_r : ℝ}
    (hs : 0 ≤ p_s) (hr : 0 ≤ p_r) (hsum : p_s + p_r ≤ 1)
    (μ : PMF (Formula m × Formula m × Formula m))
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidMisinfoKernelPMF m p_s p_r hs hr hsum)
    (hcan : ∀ x ∈ μ.support, ∀ y ∈ μ.support, kernel x.2.2 = kernel y.2.2 → x.2.2 = y.2.2)
    (f : Formula m → Formula m → Formula m → List Bool)
    (g : Formula m → List Bool → Formula m) (hpf : IsOneWayPrefixFree m f μ.support)
    (hcorr : ∀ x ∈ μ.support,
      PropositionalLogic.Entails x.1 (g x.2.2 (f x.2.1 x.1 x.2.2)) ∧
        PropositionalLogic.Entails (.and (g x.2.2 (f x.2.1 x.1 x.2.2)) (.neg x.2.2)) x.2.1)
    (hsumm : Summable (fun x ↦ (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ))) :
    logicalSemanticEntropy p_s (1 - p_r - p_s) ≤
      (∑' x, (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ)) / (2 : ℝ) ^ m := by
  let f' : Formula m → Formula m → Formula m → List Bool := fun q s r' ↦ f q s (unnegFormula r')
  let g' : Formula m → List Bool → Formula m := fun r' w ↦ g (unnegFormula r') w
  have hpair := summable_and_tsum_injective_map μ negReceiver negReceiver_injective
    (fun y ↦ ((f' y.2.1 y.1 y.2.2).length : ℝ)) hsumm
  have hsupp : ∀ {y}, y ∈ (μ.map negReceiver).support → ∃ x ∈ μ.support, negReceiver x = y :=
    (PMF.mem_support_map_iff _ _ _).mp
  have hconv := knownReceiver_converse hs le_rfl (by linarith) (by linarith) (μ.map negReceiver)
    (map_negReceiver_kernel_eq hμ) (fun y₁ hy₁ y₂ hy₂ hker ↦ by
      rcases hsupp hy₁ with ⟨x₁, hx₁, rfl⟩; rcases hsupp hy₂ with ⟨x₂, hx₂, rfl⟩
      simp only [negReceiver, kernel_neg, compl_inj_iff] at hker ⊢
      exact congrArg PropositionalLogic.PropFormula.neg (hcan x₁ hx₁ x₂ hx₂ hker)) f' g'
    (fun r' w₁ ⟨s₁, q₁, h₁, hw₁⟩ w₂ ⟨s₂, q₂, h₂, hw₂⟩ hpref ↦ by
      rcases hsupp h₁ with ⟨x₁, hx₁, hx₁_eq⟩; rcases hsupp h₂ with ⟨x₂, hx₂, hx₂_eq⟩
      simp only [negReceiver, Prod.mk.injEq] at hx₁_eq hx₂_eq
      exact hpf (unnegFormula r') w₁
        ⟨x₁.1, x₁.2.1, by simpa [← hx₁_eq.2.2, unnegFormula_neg] using hx₁,
          by simpa [f', ← hx₁_eq.1, ← hx₁_eq.2.1] using hw₁⟩
        w₂ ⟨x₂.1, x₂.2.1, by simpa [← hx₂_eq.2.2, unnegFormula_neg] using hx₂,
          by simpa [f', ← hx₂_eq.1, ← hx₂_eq.2.1] using hw₂⟩ hpref)
    (fun y hy ↦ by rcases hsupp hy with ⟨x, hx, rfl⟩; exact hcorr x hx) hpair.1
  rwa [hpair.2] at hconv

/-- **Misinformation Converse** under strong one-way correctness (`IsOneWayCorrect m f g`):
when Bob's prior `R` is inconsistent with `S` (`iidMisinfoKernelPMF`), any prefix-free one-way
protocol `(f, g)` synchronizing Bob to `Q` requires bit cost `≥ Λ(p_s, 1 - p_r - p_s)`. -/
theorem misinformation_converse {m : ℕ} {p_s p_r : ℝ}
    (hs : 0 ≤ p_s) (hr : 0 ≤ p_r) (hsum : p_s + p_r ≤ 1)
    (μ : PMF (Formula m × Formula m × Formula m))
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidMisinfoKernelPMF m p_s p_r hs hr hsum)
    (hcan : ∀ x ∈ μ.support, ∀ y ∈ μ.support, kernel x.2.2 = kernel y.2.2 → x.2.2 = y.2.2)
    (f : Formula m → Formula m → Formula m → List Bool) (g : Formula m → List Bool → Formula m)
    (hpf : IsOneWayPrefixFree m f μ.support)
    (hcorr : ∀ x ∈ μ.support, IsOneWayCorrect m f g x.1 x.2.1 x.2.2)
    (hsumm : Summable (fun x ↦ (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ))) :
    logicalSemanticEntropy p_s (1 - p_r - p_s) ≤
      (∑' x, (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ)) / (2 : ℝ) ^ m :=
  misinformation_converse_weak hs hr hsum μ hμ hcan f g hpf (fun x hx ↦ ⟨(hcorr x hx).1,
    PropositionalLogic.entails_iff_eval.mpr fun v hv ↦
      PropositionalLogic.entails_iff_eval.mp (hcorr x hx).2 v (by
        simp only [PropositionalLogic.eval_and, Bool.and_eq_true] at hv; exact hv.1)⟩) hsumm

/-- **No Need to Know**: when `Q = S` (`p_q = p_s`), one-way known-receiver protocols and
`K`-round unknown-receiver interactive protocols share the same lower bound `Λ(p_s, p_r - p_s)`. -/
theorem no_need_to_know_converse {m K : ℕ} {p_s p_r : ℝ}
    (hs : 0 ≤ p_s) (hsr : p_s ≤ p_r) (hr : p_r ≤ 1)
    (μ : PMF (Formula m × Formula m × Formula m))
    (hμ : μ.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidKernelPMF m p_s p_s p_r hs le_rfl hsr hr)
    (hcan : ∀ x ∈ μ.support, ∀ y ∈ μ.support, kernel x.2.2 = kernel y.2.2 → x.2.2 = y.2.2)
    (f : Formula m → Formula m → Formula m → List Bool) (g : Formula m → List Bool → Formula m)
    (hf_pf : IsOneWayPrefixFree m f μ.support)
    (hf_corr : ∀ x ∈ μ.support, IsOneWayWeakCorrect m f g x.1 x.2.1 x.2.2)
    (hf_summ : Summable (fun x ↦ (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ)))
    (P : InteractiveProtocol m K) (hP_pf : IsInteractivePrefixFree P μ.support)
    (hP_corr : ∀ x ∈ μ.support, IsInteractiveWeakCorrect P x.1 x.2.1 x.2.2)
    (hP_summ : Summable (fun x ↦ (μ x).toReal * (P.totalBits x.1 x.2.1 x.2.2 : ℝ))) :
    logicalSemanticEntropy p_s (p_r - p_s) ≤
        (∑' x, (μ x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ)) / (2 : ℝ) ^ m ∧
      logicalSemanticEntropy p_s (p_r - p_s) ≤
        (∑' x, (μ x).toReal * (P.totalBits x.1 x.2.1 x.2.2 : ℝ)) / (2 : ℝ) ^ m :=
  ⟨knownReceiver_converse_self hs hsr hr μ hμ hcan f g hf_pf hf_corr hf_summ,
   unknownReceiver_converse_self hs hsr hr μ hμ hcan P hP_pf hP_corr hP_summ⟩

/-- Monotonicity (antitone decay) of the finite-`m` overhead `(3 * m + 5) / 2 ^ m`. -/
lemma overhead_antitone : Antitone (fun m : ℕ ↦ (3 * (m : ℝ) + 5) / (2 : ℝ) ^ m) :=
  antitone_nat_of_succ_le fun m ↦ by
    rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]; push_cast
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hm : (0 : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ m := by positivity
    linarith

/-- Explicit exponential upper bound `(3 * (2 * n + 5) + 5) / 2 ^ (2 * n + 5) ≤ 1 / 2 ^ n`. -/
lemma overhead_two_mul_add_five_le (n : ℕ) :
    (3 * ((2 * n + 5 : ℕ) : ℝ) + 5) / (2 : ℝ) ^ (2 * n + 5) ≤ 1 / (2 : ℝ) ^ n := by
  have hreal : (3 * ((2 * n + 5 : ℕ) : ℝ) + 5) ≤ 32 * (2 : ℝ) ^ n := by
    exact_mod_cast (by omega : 3 * (2 * n + 5) + 5 ≤ 32 * (n + 1)).trans
      (Nat.mul_le_mul_left 32 Nat.lt_two_pow_self)
  rw [show (2 : ℝ) ^ (2 * n + 5) = 32 * (2 : ℝ) ^ n * (2 : ℝ) ^ n by
      rw [pow_add, two_mul, pow_add]; norm_num; ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]

/-- **Less is More (finite-`m` threshold)**: for `0 < p_s < p_q < p_r`, there exists `M : ℕ`
such that for all `m ≥ M`, the finite-`m` achievable bound `Λ(p_s, p_r - p_q) + (3 * m + 5) / 2 ^ m`
is strictly below `min (Λ(p_s, p_r - p_s)) (Λ(p_q, p_r - p_q))`. -/
theorem less_is_more_finite_m_threshold {p_s p_q p_r : ℝ}
    (hs : 0 < p_s) (hsq : p_s < p_q) (hqr : p_q < p_r) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      logicalSemanticEntropy p_s (p_r - p_q) + (3 * (m : ℝ) + 5) / (2 : ℝ) ^ m <
        min (logicalSemanticEntropy p_s (p_r - p_s)) (logicalSemanticEntropy p_q (p_r - p_q)) := by
  let gap := min (logicalSemanticEntropy p_s (p_r - p_s)) (logicalSemanticEntropy p_q (p_r - p_q)) -
    logicalSemanticEntropy p_s (p_r - p_q)
  have hgap : 0 < gap := sub_pos.mpr (less_is_more_strict_lt hs hsq hqr)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt gap⁻¹ (by norm_num : (1 : ℝ) < 2)
  refine ⟨2 * n + 5, fun m hm ↦ ?_⟩
  have h1 := (overhead_antitone hm).trans (overhead_two_mul_add_five_le n)
  have h2 : 1 / (2 : ℝ) ^ n < gap := by rw [one_div, inv_lt_comm₀ (by positivity) hgap]; exact hn
  dsimp [gap] at h2; linarith

/-- **Less is More (reconstructed kernel sandwich)**: any weakly correct reconstruction `sHat`
on `(s, q, r)` satisfies `normKernelSize s ≤ normKernelSize sHat` and
`normKernelSize (sHat ∧ r) ≤ normKernelSize q`; for `r = ⊤`, `s ⊢ sHat ⊢ q`. -/
theorem less_is_more_kernel_sandwich {m : ℕ} {s q r sHat : Formula m}
    (hs_sHat : PropositionalLogic.Entails s sHat)
    (hsHat_r_q : PropositionalLogic.Entails (.and sHat r) q) :
    normKernelSize s ≤ normKernelSize sHat ∧ normKernelSize (.and sHat r) ≤ normKernelSize q ∧
      (r = .top → PropositionalLogic.Entails sHat q ∧
        normKernelSize s ≤ normKernelSize sHat ∧ normKernelSize sHat ≤ normKernelSize q) := by
  refine ⟨normKernelSize_mono hs_sHat, normKernelSize_mono hsHat_r_q, fun hr_top ↦ ?_⟩
  subst hr_top
  have hsq : PropositionalLogic.Entails sHat q := PropositionalLogic.entails_iff_eval.mpr
    fun v hv ↦ PropositionalLogic.entails_iff_eval.mp hsHat_r_q v (by simp [hv])
  exact ⟨hsq, normKernelSize_mono hs_sHat, normKernelSize_mono hsq⟩

/-- **Price of Misinformation (strict penalty below `1 / 2`)**: for `0 < p_s ≤ p_r`,
`p_s + p_r ≤ 1`, and `p_r < 1 / 2`, any prefix-free misinformation protocol has bit cost
strictly exceeding `Λ(p_s, p_r - p_s)`. -/
theorem price_of_misinformation_converse_gt_ignorance {m : ℕ} {p_s p_r : ℝ}
    (hs : 0 < p_s) (hsr : p_s ≤ p_r) (hsum : p_s + p_r ≤ 1) (hr_half : p_r < 1 / 2)
    (μ_mis : PMF (Formula m × Formula m × Formula m))
    (hμ : μ_mis.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
      iidMisinfoKernelPMF m p_s p_r hs.le (hs.le.trans hsr) hsum)
    (hcan : ∀ x ∈ μ_mis.support, ∀ y ∈ μ_mis.support, kernel x.2.2 = kernel y.2.2 → x.2.2 = y.2.2)
    (f : Formula m → Formula m → Formula m → List Bool) (g : Formula m → List Bool → Formula m)
    (hpf : IsOneWayPrefixFree m f μ_mis.support)
    (hcorr : ∀ x ∈ μ_mis.support, IsOneWayCorrect m f g x.1 x.2.1 x.2.2)
    (hsumm : Summable (fun x ↦ (μ_mis x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ))) :
    logicalSemanticEntropy p_s (p_r - p_s) <
      (∑' x, (μ_mis x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ)) / (2 : ℝ) ^ m :=
  ((misinformation_gt_ignorance_iff hs hsr hsum).mpr hr_half).trans_le
    (misinformation_converse hs.le (hs.le.trans hsr) hsum μ_mis hμ hcan f g hpf hcorr hsumm)

/-- **Price of Misinformation (unbounded ratio as `p_r → p_s⁺`)**: for `0 < p_s < 1 / 2` and any
`C : ℝ`, there exists `δ > 0` such that for all `p_r ∈ (p_s, p_s + δ)`, `p_s + p_r ≤ 1` and every
prefix-free misinformation protocol requires normalized bit cost `> C * Λ(p_s, p_r - p_s)`. -/
theorem price_of_misinformation_unbounded_ratio {p_s : ℝ} (hs : 0 < p_s) (hs2 : 2 * p_s < 1)
    (C : ℝ) : ∃ δ > 0, ∀ (p_r : ℝ) (hlt1 : p_s < p_r), p_r < p_s + δ → ∃ hsum : p_s + p_r ≤ 1,
        C * logicalSemanticEntropy p_s (p_r - p_s) < logicalSemanticEntropy p_s (1 - p_r - p_s) ∧
        ∀ (m : ℕ) (μ_mis : PMF (Formula m × Formula m × Formula m))
          (_ : μ_mis.map (fun x ↦ (kernel x.1, kernel x.2.1, kernel x.2.2)) =
            iidMisinfoKernelPMF m p_s p_r hs.le (hs.le.trans hlt1.le) hsum)
          (_ : ∀ x ∈ μ_mis.support, ∀ y ∈ μ_mis.support,
            kernel x.2.2 = kernel y.2.2 → x.2.2 = y.2.2)
          (f : Formula m → Formula m → Formula m → List Bool)
          (g : Formula m → List Bool → Formula m) (_ : IsOneWayPrefixFree m f μ_mis.support)
          (_ : ∀ x ∈ μ_mis.support, IsOneWayCorrect m f g x.1 x.2.1 x.2.2)
          (_ : Summable (fun x ↦ (μ_mis x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ))),
          C * logicalSemanticEntropy p_s (p_r - p_s) <
            (∑' x, (μ_mis x).toReal * ((f x.2.1 x.1 x.2.2).length : ℝ)) / (2 : ℝ) ^ m := by
  rcases Metric.mem_nhdsWithin_iff.mp ((tendsto_atTop.mp
    (tendsto_misinformation_div_ignorance_atTop hs hs2)) (C + 1)) with ⟨δ₀, hδ₀_pos, hδ₀⟩
  refine ⟨min δ₀ (1 - 2 * p_s), lt_min hδ₀_pos (by linarith), fun p_r hlt1 hlt2 ↦ ?_⟩
  have hsum : p_s + p_r ≤ 1 := by linarith [min_le_right δ₀ (1 - 2 * p_s)]
  have hpos := logicalSemanticEntropy_pos hs (sub_pos.mpr hlt1)
  have hmul : (C + 1) * logicalSemanticEntropy p_s (p_r - p_s) ≤
      logicalSemanticEntropy p_s (1 - p_r - p_s) :=
    (le_div_iff₀ hpos).mp (hδ₀ ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt1)]
      linarith [min_le_left δ₀ (1 - 2 * p_s)]), hlt1⟩)
  have hstrict : C * logicalSemanticEntropy p_s (p_r - p_s) <
      logicalSemanticEntropy p_s (1 - p_r - p_s) := by nlinarith
  exact ⟨hsum, hstrict, fun m μ_mis hμ hcan f g hpf hcorr hsumm ↦ hstrict.trans_le
    (misinformation_converse hs.le (hs.le.trans hlt1.le) hsum μ_mis hμ hcan f g hpf hcorr hsumm)⟩

end MisinformationAndCorollaries
end Papers.arxiv_2501_00612
