module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Chornomaz, Yonatan Koren, Shay
   Moran, Tom Waknine, "Agnostic Learning under Targeted Poisoning: Optimal Rates and the Role
   of Randomness", arXiv:2506.03075 (v1), https://arxiv.org/abs/2506.03075. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03075.LowerBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Prod

/-!
# Multidimensional Poisoning Lower Bound and VC Excess Error Lower Bounds

Multidimensional extension of the universal functional poisoning lower bound, targeted-poisoning
excess error lower bounds for binary concept classes of Vapnik–Chervonenkis dimension $d \ge 1$,
and the clean agnostic PAC lower bound on shattered $d$-point subsets, proved under standard Lean
axioms:
- Product finite support `finsetPiCube` ($S^d \subseteq I^d$) for `samplePMF U d` and
  coordinate-replacement expectation identities (`pmfExpect_samplePMF_eval_of_support_subset`,
  `pmfExpect_samplePMF_update_of_support_subset`).
- Coordinate-lifted $d$-dimensional poisoning scheme `multiDimPoisoningScheme` and the
  multidimensional functional oblivious lower bound
  `exists_multiDim_poisoningScheme_expected_excess_ge` ($\ge \sqrt{d\eta}/16$ for $\eta < 1/d$).
- Shattered $d$-point embedding extraction `HasVCDim.exists_embedding_shatters`, uniform finite
  candidate family lower bound `exists_finite_support_excessError_ge_sqrt_sub_exp`, and
  targeted-poisoning lower bounds `exists_excessError_ge_sqrt_sub_exp`,
  `exists_excessError_ge_sqrt_sub_exp_of_log_le`, and `exists_excessError_ge_sqrt_div_36`.
- Clean agnostic PAC lower bound `exists_cleanExcessError_ge_min_sqrt_div`
  ($\mathtt{excess}_{\mathcal{H}, \mathcal{D}}(\mathcal{A}, n) \ge \min(\sqrt{d/n}, 1) / 16$) via
  Assouad's hypercube averaging, Hellinger affinity tensorization, and Cauchy–Schwarz, plus its
  poisoned corollary `exists_excessError_ge_min_sqrt_div`.

## Main declarations

- `Papers.arxiv-2506.03075.finsetPiCube`,
  `Papers.arxiv-2506.03075.pmfExpect_samplePMF_eval_of_support_subset`,
  `Papers.arxiv-2506.03075.pmfExpect_samplePMF_update_of_support_subset`.
- `Papers.arxiv-2506.03075.multiDimPoisoningScheme`,
  `Papers.arxiv-2506.03075.hasPoisoningBudget_multiDimPoisoningScheme`,
  `Papers.arxiv-2506.03075.exists_multiDim_poisoningScheme_expected_excess_ge`.
- `Papers.arxiv-2506.03075.HasVCDim.exists_embedding_shatters`,
  `Papers.arxiv-2506.03075.exists_finite_support_excessError_ge_sqrt_sub_exp`,
  `Papers.arxiv-2506.03075.exists_excessError_ge_sqrt_sub_exp`,
  `Papers.arxiv-2506.03075.exists_excessError_ge_sqrt_sub_exp_of_log_le`,
  `Papers.arxiv-2506.03075.exists_excessError_ge_sqrt_div_36`.
- `Papers.arxiv-2506.03075.learnerLoss_coinPMF_eq`,
  `Papers.arxiv-2506.03075.cleanExcessError_coinPMF_eq`,
  `Papers.arxiv-2506.03075.exists_cleanExcessError_ge_min_sqrt_div`,
  `Papers.arxiv-2506.03075.exists_excessError_ge_min_sqrt_div`.

## Source correspondence

Corresponds to `arXiv-version.tex` (`arXiv:2506.03075v1`):
- Section 5 (`\label{Thm:Main-Result}`, line 828): `exists_cleanExcessError_ge_min_sqrt_div`,
  `exists_excessError_ge_min_sqrt_div`.
- Section 5.1.2 (lines 1391–1584): Lemma 13 (`\label{Lem:Hard-multidim}`, lines 1391–1461) and
  Lemma 14 (`\label{Lem:Lower}`, lines 1511–1584).

## Formalization Notes

In Lemma 14 (`\label{Lem:Lower}`, lines 1514 and 1518 of `arXiv:2506.03075v1`), the displayed
inequalities retain an extraneous $\inf_{h \in \mathcal{H}} L_{\mathcal{D}_u}(h) +$ summand on
the right-hand side of $\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) :=
L_{\mathcal{D}, \eta}(\mathcal{A}, n) - \inf_{h \in \mathcal{H}} L_{\mathcal{D}}(h)$, whereas
lines 1533–1536 of the proof and Theorem 4 (`\label{Thm:Main-Result}`, line 811) state and prove
the intended excess-error lower bounds without the duplicated infimum term (formalized in
`exists_excessError_ge_sqrt_sub_exp` and `exists_excessError_ge_sqrt_div_36`; see
`README.md#formalization-notes`).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2506_03075

/-! ### 1. Product Bias Support and Coordinate-Replacement Expectations -/

/-- Finite product grid $S^d \subseteq (\mathrm{Fin}\,d \to \mathbb{R})$ of bias vectors with
coordinates in `S : Finset ℝ`. -/
def finsetPiCube (d : ℕ) (S : Finset ℝ) : Finset (Fin d → ℝ) := Fintype.piFinset (fun _ : Fin d ↦ S)

/-- Definitional expansion of `finsetPiCube`. -/
lemma finsetPiCube_def (d : ℕ) (S : Finset ℝ) :
    finsetPiCube d S = Fintype.piFinset (fun _ : Fin d ↦ S) := rfl

/-- Membership characterization for `finsetPiCube`: $u \in S^d \iff \forall i, u_i \in S$. -/
@[simp, grind =] theorem mem_finsetPiCube_iff {d : ℕ} {S : Finset ℝ} {u : Fin d → ℝ} :
    u ∈ finsetPiCube d S ↔ ∀ i : Fin d, u i ∈ S := Fintype.mem_piFinset

/-- When `S` is contained in `BiasInterval`, `finsetPiCube d S` is contained in `BiasCube d`. -/
theorem finsetPiCube_subset_biasCube {d : ℕ} {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ BiasInterval) :
    (finsetPiCube d S : Set (Fin d → ℝ)) ⊆ BiasCube d :=
  fun _ hu i ↦ hS (mem_finsetPiCube_iff.mp hu i)

/-- `finsetPiCube d S` is nonempty whenever `S` is nonempty. -/
theorem finsetPiCube_nonempty {d : ℕ} {S : Finset ℝ} (hS : S.Nonempty) :
    (finsetPiCube d S).Nonempty := Fintype.piFinset_nonempty.mpr fun _ ↦ hS

/-- If `U : PMF ℝ` vanishes outside `S`, `samplePMF U d` vanishes outside `finsetPiCube d S`. -/
theorem samplePMF_eq_zero_of_notMem_finsetPiCube {d : ℕ} {U : PMF ℝ} {S : Finset ℝ}
    (hU : ∀ t ∉ S, U t = 0) {u : Fin d → ℝ} (hu : u ∉ finsetPiCube d S) :
    samplePMF U d u = 0 := by
  rw [mem_finsetPiCube_iff] at hu; push Not at hu; obtain ⟨j, hj⟩ := hu
  rw [samplePMF_apply]; exact Finset.prod_eq_zero (Finset.mem_univ j) (hU (u j) hj)

private lemma sum_toReal_eq_one_of_support_subset {α : Type*} {D : PMF α} {S : Finset α}
    (hD : ∀ a ∉ S, D a = 0) : ∑ a ∈ S, (D a).toReal = 1 := by
  rw [← tsum_pmf_toReal D]; exact (tsum_eq_sum fun a ha ↦ by simp [hD a ha]).symm

private lemma support_finset_nonempty {α : Type*} {D : PMF α} {S : Finset α}
    (hD : ∀ a ∉ S, D a = 0) : S.Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h1 := sum_toReal_eq_one_of_support_subset hD; simp [hemp] at h1

private lemma pmfExpect_add_of_support_subset {α : Type*} {D : PMF α} {S : Finset α}
    (hD : ∀ a ∉ S, D a = 0) (f g : α → ℝ) :
    pmfExpect D (fun a ↦ f a + g a) = pmfExpect D f + pmfExpect D g := by
  simp only [pmfExpect_eq_sum_of_support_subset D S hD, mul_add, Finset.sum_add_distrib]

private lemma pmfExpect_sub_of_support_subset {α : Type*} {D : PMF α} {S : Finset α}
    (hD : ∀ a ∉ S, D a = 0) (f g : α → ℝ) :
    pmfExpect D (fun a ↦ f a - g a) = pmfExpect D f - pmfExpect D g := by
  simp only [pmfExpect_eq_sum_of_support_subset D S hD, mul_sub, Finset.sum_sub_distrib]

private lemma pmfExpect_finset_sum_of_support_subset {α ι : Type*} {D : PMF α} {S : Finset α}
    (hD : ∀ a ∉ S, D a = 0) (s : Finset ι) (f : ι → α → ℝ) :
    pmfExpect D (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, pmfExpect D (fun a ↦ f i a) := by
  simp only [pmfExpect_eq_sum_of_support_subset D S hD, Finset.mul_sum]; exact Finset.sum_comm

private lemma pmfExpect_mem_Icc_of_support_subset {α : Type*} {D : PMF α} {S : Finset α}
    (hD : ∀ a ∉ S, D a = 0) {f : α → ℝ} {lo hi : ℝ} (hmem : ∀ a ∈ S, f a ∈ Set.Icc lo hi) :
    pmfExpect D f ∈ Set.Icc lo hi := by
  rw [pmfExpect_eq_sum_of_support_subset D S hD]
  have hsum := sum_toReal_eq_one_of_support_subset hD
  refine ⟨?_, ?_⟩
  · calc lo = ∑ a ∈ S, (D a).toReal * lo := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ a ∈ S, (D a).toReal * f a := Finset.sum_le_sum fun a ha ↦
          mul_le_mul_of_nonneg_left (hmem a ha).1 ENNReal.toReal_nonneg
  · calc ∑ a ∈ S, (D a).toReal * f a
      _ ≤ ∑ a ∈ S, (D a).toReal * hi := Finset.sum_le_sum fun a ha ↦
          mul_le_mul_of_nonneg_left (hmem a ha).2 ENNReal.toReal_nonneg
      _ = hi := by rw [← Finset.sum_mul, hsum, one_mul]

private lemma sum_finsetPiCube_eq_univ {d : ℕ} (S : Finset ℝ) (K : (Fin d → ℝ) → ℝ) :
    ∑ u ∈ finsetPiCube d S, K u = ∑ v : Fin d → S, K (fun j ↦ (v j : ℝ)) :=
  (Finset.sum_bij (fun (v : Fin d → S) _ ↦ fun j ↦ (v j : ℝ))
    (fun v _ ↦ mem_finsetPiCube_iff.mpr fun j ↦ (v j).2)
    (fun _ _ _ _ h ↦ funext fun j ↦ Subtype.ext (congrFun h j))
    (fun u hu ↦ ⟨fun j ↦ ⟨u j, mem_finsetPiCube_iff.mp hu j⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma pmfExpect_samplePMF_split {d : ℕ} {U : PMF ℝ} {S : Finset ℝ}
    (hU : ∀ t ∉ S, U t = 0) (i : Fin d) (K : (Fin d → ℝ) → ℝ) :
    let baseVec : ({j : Fin d // j ≠ i} → S) → (Fin d → ℝ) :=
      fun r j ↦ if hj : j = i then 0 else (r ⟨j, hj⟩ : ℝ)
    let restWeight : ({j : Fin d // j ≠ i} → S) → ℝ :=
      fun r ↦ ∏ j ∈ Finset.univ.erase i, (U (baseVec r j)).toReal
    pmfExpect (samplePMF U d) K =
      ∑ a : S, (U (a : ℝ)).toReal *
        ∑ r : {j : Fin d // j ≠ i} → S,
          restWeight r * K (Function.update (baseVec r) i (a : ℝ)) := by
  intro baseVec restWeight
  have hsupp : ∀ u ∉ finsetPiCube d S, samplePMF U d u = 0 := fun _ ↦
    samplePMF_eq_zero_of_notMem_finsetPiCube hU
  rw [pmfExpect_eq_sum_of_support_subset (samplePMF U d) (finsetPiCube d S) hsupp,
    sum_finsetPiCube_eq_univ,
    ← Equiv.sum_comp (Equiv.funSplitAt i S).symm
      (fun v : Fin d → S ↦ (samplePMF U d (fun j ↦ (v j : ℝ))).toReal * K (fun j ↦ (v j : ℝ))),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hvec : (fun j : Fin d ↦ ((((Equiv.funSplitAt i S).symm (a, r)) j : S) : ℝ)) =
      Function.update (baseVec r) i (a : ℝ) := by
    ext j; by_cases hj : j = i
    · subst hj; simp [Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [Equiv.funSplitAt, Equiv.piSplitAt, baseVec, hj]
  rw [hvec, samplePMF_apply, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  have hprod : (∏ j ∈ Finset.univ.erase i,
      (U (Function.update (baseVec r) i (a : ℝ) j)).toReal) = restWeight r :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod]; ring

private lemma pmfExpect_samplePMF_coord_inv {d : ℕ} {U : PMF ℝ} {S : Finset ℝ}
    (hU : ∀ t ∉ S, U t = 0) (i : Fin d) (H : ℝ → (Fin d → ℝ) → ℝ)
    (hH : ∀ (t : ℝ) (u : Fin d → ℝ) (x : ℝ), H t (Function.update u i x) = H t u) :
    pmfExpect (samplePMF U d) (fun u ↦ H (u i) u) =
      pmfExpect U (fun t ↦ pmfExpect (samplePMF U d) (fun u ↦ H t u)) := by
  let baseVec : ({j : Fin d // j ≠ i} → S) → (Fin d → ℝ) :=
    fun r j ↦ if hj : j = i then 0 else (r ⟨j, hj⟩ : ℝ)
  let restWeight : ({j : Fin d // j ≠ i} → S) → ℝ :=
    fun r ↦ ∏ j ∈ Finset.univ.erase i, (U (baseVec r j)).toReal
  have hLHS : pmfExpect (samplePMF U d) (fun u ↦ H (u i) u) =
      ∑ a : S, (U (a : ℝ)).toReal *
        ∑ r : {j : Fin d // j ≠ i} → S, restWeight r * H (a : ℝ) (baseVec r) := by
    rw [pmfExpect_samplePMF_split hU i (fun u ↦ H (u i) u)]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg ((U (a : ℝ)).toReal * ·) ?_
    exact Finset.sum_congr rfl fun r _ ↦ congrArg (restWeight r * ·)
      (by rw [Function.update_self, hH])
  have hinner : ∀ t : ℝ, pmfExpect (samplePMF U d) (fun u ↦ H t u) =
      ∑ r : {j : Fin d // j ≠ i} → S, restWeight r * H t (baseVec r) := fun t ↦ by
    rw [pmfExpect_samplePMF_split hU i (fun u ↦ H t u)]
    have hcongr : (∑ a : S, (U (a : ℝ)).toReal *
        ∑ r : {j : Fin d // j ≠ i} → S,
          restWeight r * H t (Function.update (baseVec r) i (a : ℝ))) =
        ∑ a : S, (U (a : ℝ)).toReal *
          ∑ r : {j : Fin d // j ≠ i} → S, restWeight r * H t (baseVec r) :=
      Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [hH])
    rw [hcongr, ← Finset.sum_mul, Finset.sum_coe_sort S (fun s ↦ (U s).toReal),
      sum_toReal_eq_one_of_support_subset hU, one_mul]
  rw [hLHS, pmfExpect_eq_sum_of_support_subset U S hU]
  simp_rw [hinner]
  exact Finset.sum_coe_sort S
    (fun t ↦ (U t).toReal * ∑ r : {j : Fin d // j ≠ i} → S, restWeight r * H t (baseVec r))

/-- Coordinate projection expectation identity for finite-support `U : PMF ℝ`: for every
$i \in \mathrm{Fin}\,d$ and $h : \mathbb{R} \to \mathbb{R}$,
$\mathbb{E}_{u \sim \mathcal{U}^d}[h(u_i)] = \mathbb{E}_{t \sim \mathcal{U}}[h(t)]$. -/
theorem pmfExpect_samplePMF_eval_of_support_subset {d : ℕ} {U : PMF ℝ} {S : Finset ℝ}
    (hU : ∀ t ∉ S, U t = 0) (i : Fin d) (h : ℝ → ℝ) :
    pmfExpect (samplePMF U d) (fun u ↦ h (u i)) = pmfExpect U h := by
  simpa [pmfExpect_const] using pmfExpect_samplePMF_coord_inv hU i (fun t _ ↦ h t) (fun _ _ _ ↦ rfl)

/-- Coordinate-replacement expectation identity for finite-support `U : PMF ℝ`: replacing the
$i$-th coordinate of $u \sim \mathcal{U}^d$ by $\varphi(u_i)$ has the same expectation as drawing
$t \sim \mathcal{U}$ independently and replacing coordinate $i$ of $u \sim \mathcal{U}^d$ by
$\varphi(t)$. -/
theorem pmfExpect_samplePMF_update_of_support_subset {d : ℕ} {U : PMF ℝ} {S : Finset ℝ}
    (hU : ∀ t ∉ S, U t = 0) (i : Fin d) (φ : ℝ → ℝ) (g : (Fin d → ℝ) → ℝ) :
    pmfExpect (samplePMF U d) (fun u ↦ g (Function.update u i (φ (u i)))) =
      pmfExpect U (fun t ↦ pmfExpect (samplePMF U d) (fun u ↦ g (Function.update u i (φ t)))) :=
  pmfExpect_samplePMF_coord_inv hU i (fun t u ↦ g (Function.update u i (φ t))) (fun _ _ _ ↦ by simp)

/-! ### 2. Multidimensional Functional Lower Bound -/

/-- Coordinate-wise $d$-dimensional poisoning scheme $\xi_{i, y}(u) :=
(u_1, \dots, \hat{\xi}_y(u_i), \dots, u_d)$ lifted from a 1D pair
$(\xi_{\mathrm{false}}, \xi_{\mathrm{true}})$. -/
def multiDimPoisoningScheme (d : ℕ) (ξ_false ξ_true : ℝ → ℝ) : PoisoningScheme d :=
  fun i y u ↦ Function.update u i ((if y then ξ_true else ξ_false) (u i))

/-- Definitional expansion of `multiDimPoisoningScheme`. -/
lemma multiDimPoisoningScheme_def (d : ℕ) (ξ_false ξ_true : ℝ → ℝ)
    (i : Fin d) (y : Bool) (u : Fin d → ℝ) :
    multiDimPoisoningScheme d ξ_false ξ_true i y u =
      Function.update u i ((if y then ξ_true else ξ_false) (u i)) := rfl

/-- If $(\xi_{\mathrm{false}}, \xi_{\mathrm{true}})$ maps `BiasInterval` to itself with 1D budget
$d\eta$, then `multiDimPoisoningScheme d ξ_false ξ_true` has budget $\eta$ on `BiasCube d`
for $d \ge 1$. -/
theorem hasPoisoningBudget_multiDimPoisoningScheme {d : ℕ} (hd : 1 ≤ d) {η : ℝ}
    {ξ_false ξ_true : ℝ → ℝ}
    (hmem : ∀ t ∈ BiasInterval, ξ_false t ∈ BiasInterval ∧ ξ_true t ∈ BiasInterval)
    (hdist : ∀ t ∈ BiasInterval, |ξ_false t - t| ≤ (d : ℝ) * η ∧ |ξ_true t - t| ≤ (d : ℝ) * η) :
    HasPoisoningBudget η (multiDimPoisoningScheme d ξ_false ξ_true) := by
  rw [hasPoisoningBudget_def]; refine ⟨fun i y u hu j ↦ ?_, fun i y u hu ↦ ?_⟩
  · rw [multiDimPoisoningScheme_def]; by_cases hj : j = i
    · subst hj; rw [Function.update_self]
      exact Bool.rec (hmem (u j) (hu j)).1 (hmem (u j) (hu j)).2 y
    · rw [Function.update_of_ne hj]; exact hu j
  · rw [biasCubeDist_def, multiDimPoisoningScheme_def, Finset.sum_eq_single i
      (fun j _ hj ↦ by rw [Function.update_of_ne hj, sub_self, abs_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim), Function.update_self]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hle : |(if y then ξ_true else ξ_false) (u i) - u i| ≤ (d : ℝ) * η :=
      Bool.rec (hdist (u i) (hu i)).1 (hdist (u i) (hu i)).2 y
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hd_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hd_pos.ne' η)

/-- **Multidimensional functional lower bound**: for $d \ge 1$ and $\eta \in (0, 1/d)$, there exist
a finite-support distribution $\mathcal{U}$ on `BiasInterval` and a $d$-dimensional poisoning scheme
$\xi$ with budget $\eta$ such that $\mathbb{E}_{u \sim \mathcal{U}^d}
[\mathtt{excess}_{u, \xi}^{\mathtt{obl}}(G)] \ge \sqrt{d\eta}/16$ for every $G : I^d \to I^d$. -/
theorem exists_multiDim_poisoningScheme_expected_excess_ge {d : ℕ} (hd : 1 ≤ d)
    {η : ℝ} (hη₀ : 0 < η) (hη : η < 1 / (d : ℝ)) :
    ∃ (U : PMF ℝ) (S_U : Finset ℝ) (ξ : PoisoningScheme d),
      (S_U : Set ℝ) ⊆ BiasInterval ∧ (∀ t ∉ S_U, U t = 0) ∧ HasPoisoningBudget η ξ ∧
      ∀ G : (Fin d → ℝ) → (Fin d → ℝ), (∀ u ∈ BiasCube d, G u ∈ BiasCube d) →
        √((d : ℝ) * η) / 16 ≤ pmfExpect (samplePMF U d) (fun u ↦ schemeOblExcess u ξ G) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdη_lt : (d : ℝ) * η < 1 :=
    (mul_lt_mul_of_pos_left hη hd_pos).trans_eq (mul_one_div_cancel hd_pos.ne')
  obtain ⟨U, S_U, ξ_false, ξ_true, hS_U, hU_supp, hξ_mem, hξ_dist, h1D⟩ :=
    exists_oneDim_poisoningScheme_expected_excess_ge (mul_pos hd_pos hη₀) hdη_lt
  let ξ : PoisoningScheme d := multiDimPoisoningScheme d ξ_false ξ_true
  have hsupp_d : ∀ u ∉ finsetPiCube d S_U, samplePMF U d u = 0 := fun _ ↦
    samplePMF_eq_zero_of_notMem_finsetPiCube hU_supp
  refine ⟨U, S_U, ξ, hS_U, hU_supp,
    hasPoisoningBudget_multiDimPoisoningScheme hd hξ_mem hξ_dist, fun G hG ↦ ?_⟩
  let F_coord (i : Fin d) (t : ℝ) : ℝ :=
    pmfExpect (samplePMF U d) (fun u ↦ G (Function.update u i t) i)
  let F (t : ℝ) : ℝ := (d : ℝ)⁻¹ * ∑ i : Fin d, F_coord i t
  have hF_coord_mem : ∀ (i : Fin d) {t : ℝ}, t ∈ BiasInterval → F_coord i t ∈ BiasInterval :=
    fun i {t} ht ↦ pmfExpect_mem_Icc_of_support_subset hsupp_d fun u hu ↦ by
      have hu_cube := finsetPiCube_subset_biasCube hS_U hu
      refine hG _ (fun j ↦ ?_) i
      by_cases hj : j = i
      · subst hj; simpa using ht
      · simpa [hj] using hu_cube j
  have hF_mem : ∀ t ∈ BiasInterval, F t ∈ BiasInterval := fun t ht ↦ by
    have hmem := pmfExpect_mem_Icc_of_support_subset (D := uniformFinPMF hd) (S := Finset.univ)
      (fun i hi ↦ (hi (Finset.mem_univ i)).elim) (f := fun i ↦ F_coord i t)
      (fun i _ ↦ hF_coord_mem i ht)
    rwa [pmfExpect_uniformFinPMF] at hmem
  have hEq : pmfExpect (samplePMF U d) (fun u ↦ schemeOblExcess u ξ G) =
      pmfExpect U (fun t ↦ oneDimSchemeOblExcess t ξ_false ξ_true F) := by
    have hpt_u : ∀ u : Fin d → ℝ, schemeOblExcess u ξ G =
        (d : ℝ)⁻¹ * ∑ i : Fin d,
          ((1 / 2 + u i) * (1 / 2 - G (Function.update u i (ξ_true (u i))) i) +
            (1 / 2 - u i) * (1 / 2 + G (Function.update u i (ξ_false (u i))) i) -
            min (1 / 2 - u i) (1 / 2 + u i)) := fun u ↦ by
      rw [schemeOblExcess_def, schemeOblLoss_def, ← mul_sub, ← Finset.sum_sub_distrib]; rfl
    simp_rw [hpt_u]
    rw [pmfExpect_const_mul, pmfExpect_finset_sum_of_support_subset hsupp_d]
    have hcoord_i : ∀ i : Fin d,
        pmfExpect (samplePMF U d) (fun u ↦
          (1 / 2 + u i) * (1 / 2 - G (Function.update u i (ξ_true (u i))) i) +
            (1 / 2 - u i) * (1 / 2 + G (Function.update u i (ξ_false (u i))) i) -
            min (1 / 2 - u i) (1 / 2 + u i)) =
        pmfExpect U (fun t ↦ oneDimSchemeOblExcess t ξ_false ξ_true (F_coord i)) := fun i ↦ by
      let H_i : ℝ → (Fin d → ℝ) → ℝ := fun t u ↦
        (1 / 2 + t) * (1 / 2 - G (Function.update u i (ξ_true t)) i) +
          (1 / 2 - t) * (1 / 2 + G (Function.update u i (ξ_false t)) i) -
          min (1 / 2 - t) (1 / 2 + t)
      rw [pmfExpect_samplePMF_coord_inv hU_supp i H_i (fun _ _ _ ↦ by simp [H_i])]
      congr 1; ext t; dsimp [H_i]
      rw [pmfExpect_sub_of_support_subset hsupp_d, pmfExpect_add_of_support_subset hsupp_d,
        pmfExpect_const, pmfExpect_const_mul, pmfExpect_const_mul,
        pmfExpect_sub_of_support_subset hsupp_d, pmfExpect_add_of_support_subset hsupp_d,
        pmfExpect_const]; rfl
    simp_rw [hcoord_i]
    rw [← pmfExpect_finset_sum_of_support_subset hU_supp, ← pmfExpect_const_mul]
    congr 1; ext t; simp only [oneDimSchemeOblExcess_def, oneDimSchemeOblLoss_def, F]
    have hlin : ∑ i : Fin d,
        ((1 / 2 + t) * (1 / 2 - F_coord i (ξ_true t)) +
          (1 / 2 - t) * (1 / 2 + F_coord i (ξ_false t)) - min (1 / 2 - t) (1 / 2 + t)) =
        (d : ℝ) * (1 / 2 - min (1 / 2 - t) (1 / 2 + t)) -
          (1 / 2 + t) * (∑ i : Fin d, F_coord i (ξ_true t)) +
          (1 / 2 - t) * (∑ i : Fin d, F_coord i (ξ_false t)) := by
      have hterm : ∀ i : Fin d,
          (1 / 2 + t) * (1 / 2 - F_coord i (ξ_true t)) +
            (1 / 2 - t) * (1 / 2 + F_coord i (ξ_false t)) - min (1 / 2 - t) (1 / 2 + t) =
          (1 / 2 - min (1 / 2 - t) (1 / 2 + t)) - (1 / 2 + t) * F_coord i (ξ_true t) +
            (1 / 2 - t) * F_coord i (ξ_false t) := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hlin]; field_simp [hd_pos.ne']; ring
  rw [hEq]; exact h1D F hF_mem

/-! ### 3. VC Excess Error Lower Bounds under Targeted Poisoning -/

/-- Extract a $d$-element embedding $x : \mathrm{Fin}\,d \hookrightarrow X$ whose range is
shattered by $\mathcal{H}$ from `HasVCDim H d`. -/
theorem HasVCDim.exists_embedding_shatters {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) : ∃ x : Fin d ↪ X, Shatters H (Set.range x) := by
  obtain ⟨s, hs_card, hshat⟩ := hvc.exists_shatters
  let e : Fin d ≃ s := (s.equivFinOfCardEq hs_card).symm
  let x : Fin d ↪ X := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hrange : Set.range x = (s : Set X) := by
    ext y; refine ⟨by rintro ⟨i, rfl⟩; exact (e i).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp [x]⟩⟩
  exact ⟨x, hrange ▸ hshat⟩

/-- **Uniform finite candidate family lower bound**: for `HasVCDim H d` ($d \ge 1$) and
$\eta \in (0, 1/d)$, there exists a nonempty finite set `D_set : Finset (PMF (X × Bool))` depending
only on $(\mathcal{H}, d, \eta)$ such that for every learner $\mathcal{A}$ and $n > 0$, some
$\mathcal{D} \in \mathtt{D\_set}$ forces $\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}
(\mathcal{A}, n) \ge \frac{\sqrt{d\eta}}{16\sqrt{2}} - e^{-\eta n / 6}$. -/
theorem exists_finite_support_excessError_ge_sqrt_sub_exp {X : Type*} {H : Set (X → Bool)}
    {d : ℕ} (hvc : HasVCDim H d) (hd : 1 ≤ d) {η : ℝ} (hη₀ : 0 < η) (hη : η < 1 / (d : ℝ)) :
    ∃ D_set : Finset (PMF (X × Bool)), D_set.Nonempty ∧
      ∀ (A : RandomizedLearner X) {n : ℕ}, 0 < n →
        ∃ D ∈ D_set,
          √((d : ℝ) * η) / (16 * √2) - Real.exp (-η * (n : ℝ) / 6) ≤ excessError H D η A n := by
  let _ := Classical.decEq (PMF (X × Bool))
  obtain ⟨x, hshat⟩ := hvc.exists_embedding_shatters
  have hη2_pos : 0 < η / 2 := by linarith
  have hη2_lt_inv : η / 2 < 1 / (d : ℝ) := by linarith
  obtain ⟨U, S_U, ξ, hS_U, hU_supp, hξ_bud, h_multi⟩ :=
    exists_multiDim_poisoningScheme_expected_excess_ge hd hη2_pos hη2_lt_inv
  have hsupp_d : ∀ u ∉ finsetPiCube d S_U, samplePMF U d u = 0 := fun _ ↦
    samplePMF_eq_zero_of_notMem_finsetPiCube hU_supp
  refine ⟨(finsetPiCube d S_U).image (coinPMF hd x),
    (finsetPiCube_nonempty (support_finset_nonempty hU_supp)).image _, fun A {n} hn ↦ ?_⟩
  obtain ⟨u, hu_mem, hu_ge⟩ := exists_mem_of_pmfExpect_ge hsupp_d
    (h_multi (learnerBiasMap hd x A n) (fun u _ ↦ learnerBiasMap_mem_biasCube hd x A n u))
  have h_obl := schemeOblExcess_learnerBiasMap_le_oblExcessError hd x hshat
    (finsetPiCube_subset_biasCube hS_U hu_mem) hξ_bud A n
  have h_reg := oblExcessError_le_excessError_two_mul_add_exp H (coinPMF hd x u) hη2_pos A hn
  have hsqrt_eq : √((d : ℝ) * (η / 2)) / 16 = √((d : ℝ) * η) / (16 * √2) := by
    rw [(by ring : (d : ℝ) * (η / 2) = (d : ℝ) * η / 2),
      Real.sqrt_div (by positivity : 0 ≤ (d : ℝ) * η), div_div, mul_comm √2 16]
  rw [(by ring : 2 * (η / 2) = η), (by ring : -(n : ℝ) * (η / 2) / 3 = -η * (n : ℝ) / 6)] at h_reg
  exact ⟨coinPMF hd x u, Finset.mem_image_of_mem _ hu_mem, by linarith⟩

/-- **Targeted-poisoning excess error lower bound (general sample size)**: for `HasVCDim H d`
($d \ge 1$), learner $\mathcal{A}$, $\eta \in (0, 1/d)$, and $n > 0$, some distribution
$\mathcal{D}$ forces $\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) \ge
\frac{\sqrt{d\eta}}{16\sqrt{2}} - e^{-\eta n / 6}$. -/
theorem exists_excessError_ge_sqrt_sub_exp {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) (hd : 1 ≤ d) (A : RandomizedLearner X)
    {η : ℝ} (hη₀ : 0 < η) (hη : η < 1 / (d : ℝ)) {n : ℕ} (hn : 0 < n) :
    ∃ D : PMF (X × Bool),
      √((d : ℝ) * η) / (16 * √2) - Real.exp (-η * (n : ℝ) / 6) ≤ excessError H D η A n := by
  obtain ⟨_, _, h⟩ := exists_finite_support_excessError_ge_sqrt_sub_exp hvc hd hη₀ hη
  obtain ⟨D, _, hD⟩ := h A hn; exact ⟨D, hD⟩

private lemma pos_of_six_div_mul_log_le {d : ℕ} (hd : 1 ≤ d) {η : ℝ} (hη₀ : 0 < η)
    (hη : η < 1 / (d : ℝ)) {n : ℕ}
    (hn : (6 / η) * Real.log (64 / √((d : ℝ) * η)) ≤ (n : ℝ)) : 0 < n := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdη_lt : (d : ℝ) * η < 1 :=
    (mul_lt_mul_of_pos_left hη hd_pos).trans_eq (mul_one_div_cancel hd_pos.ne')
  have hsqrt_pos : 0 < √((d : ℝ) * η) := Real.sqrt_pos.mpr (mul_pos hd_pos hη₀)
  have hsqrt_le : √((d : ℝ) * η) ≤ 1 := Real.sqrt_le_one.mpr hdη_lt.le
  have hlog_pos : 0 < Real.log (64 / √((d : ℝ) * η)) :=
    Real.log_pos ((one_lt_div hsqrt_pos).mpr (by linarith))
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hn)

/-- **Targeted-poisoning excess error lower bound above the logarithmic sample threshold**: when
$n \ge \frac{6}{\eta} \log \frac{64}{\sqrt{d\eta}}$, positivity $n > 0$ holds automatically and
some distribution $\mathcal{D}$ forces $\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}
(\mathcal{A}, n) \ge \frac{\sqrt{d\eta}}{16\sqrt{2}} - e^{-\eta n / 6}$. -/
theorem exists_excessError_ge_sqrt_sub_exp_of_log_le {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) (hd : 1 ≤ d) (A : RandomizedLearner X)
    {η : ℝ} (hη₀ : 0 < η) (hη : η < 1 / (d : ℝ))
    {n : ℕ} (hn : (6 / η) * Real.log (64 / √((d : ℝ) * η)) ≤ (n : ℝ)) :
    ∃ D : PMF (X × Bool),
      √((d : ℝ) * η) / (16 * √2) - Real.exp (-η * (n : ℝ) / 6) ≤ excessError H D η A n :=
  exists_excessError_ge_sqrt_sub_exp hvc hd A hη₀ hη (pos_of_six_div_mul_log_le hd hη₀ hη hn)

/-- **Quantitative $\sqrt{d\eta} / 36$ lower bound**: for `HasVCDim H d` ($d \ge 1$), learner
$\mathcal{A}$, $\eta \in (0, 1/d)$, and $n \ge \frac{6}{\eta} \log \frac{64}{\sqrt{d\eta}}$, some
distribution $\mathcal{D}$ forces $\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n)
\ge \frac{\sqrt{d\eta}}{36}$. -/
theorem exists_excessError_ge_sqrt_div_36 {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) (hd : 1 ≤ d) (A : RandomizedLearner X)
    {η : ℝ} (hη₀ : 0 < η) (hη : η < 1 / (d : ℝ))
    {n : ℕ} (hn : (6 / η) * Real.log (64 / √((d : ℝ) * η)) ≤ (n : ℝ)) :
    ∃ D : PMF (X × Bool), √((d : ℝ) * η) / 36 ≤ excessError H D η A n := by
  obtain ⟨D, hD⟩ := exists_excessError_ge_sqrt_sub_exp_of_log_le hvc hd A hη₀ hη hn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √((d : ℝ) * η) := Real.sqrt_pos.mpr (mul_pos hd_pos hη₀)
  have hlog_le : Real.log (64 / √((d : ℝ) * η)) ≤ η * (n : ℝ) / 6 := by
    have hmul := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ η / 6)
    have hcancel : (η / 6) * ((6 / η) * Real.log (64 / √((d : ℝ) * η))) =
        Real.log (64 / √((d : ℝ) * η)) := by field_simp [hη₀.ne']
    linarith
  have hexp_le : Real.exp (-η * (n : ℝ) / 6) ≤ √((d : ℝ) * η) / 64 := by
    refine (Real.exp_le_exp.mpr (by linarith : -η * (n : ℝ) / 6 ≤
      -Real.log (64 / √((d : ℝ) * η)))).trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 64 / √((d : ℝ) * η)), inv_div]
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have h25 : 25 * √2 ≤ 36 := by nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2), hsqrt2_pos]
  have hconst : (1 : ℝ) / 36 ≤ 1 / (16 * √2) - 1 / 64 := by
    have hiff : (25 : ℝ) / 576 ≤ 1 / (16 * √2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  have hmain : √((d : ℝ) * η) / 36 ≤
      √((d : ℝ) * η) / (16 * √2) - √((d : ℝ) * η) / 64 := by
    simpa only [div_eq_mul_inv, mul_sub, one_mul] using
      mul_le_mul_of_nonneg_left hconst hsqrt_pos.le
  exact ⟨D, by linarith⟩

/-! ### 4. Clean Agnostic PAC Lower Bound via Assouad and Hellinger Affinity -/

/-- Exact clean expected loss of learner $\mathcal{A}$ under $\mathcal{D}_u$ ($u \in I^d$) via
`learnerBiasMap`. -/
theorem learnerLoss_coinPMF_eq {X : Type*} {d : ℕ} (hd : 1 ≤ d) (x : Fin d ↪ X)
    {u : Fin d → ℝ} (hu : u ∈ BiasCube d) (A : RandomizedLearner X) (n : ℕ) :
    learnerLoss (coinPMF hd x u) A n =
      (d : ℝ)⁻¹ * ∑ i : Fin d,
        ((1 / 2 + u i) * (1 / 2 - learnerBiasMap hd x A n u i) +
          (1 / 2 - u i) * (1 / 2 + learnerBiasMap hd x A n u i)) := by
  let D := coinPMF hd x u
  let g (z : X × Bool) : ℝ :=
    pmfExpect (samplePMF D n) (fun S ↦ seedExpect (fun r ↦ labelLoss (A.predict r S z.1) z.2))
  have hcomm : learnerLoss D A n = pmfExpect D g :=
    pmfExpect_comm (samplePMF D n) D zero_le_one fun _ _ ↦ by
      rw [abs_of_nonneg (seedExpect_nonneg _)]
      exact seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _
  have hg_bdd : ∀ z : X × Bool, |g z| ≤ 1 := fun _ ↦ by
    rw [abs_of_nonneg (pmfExpect_nonneg fun _ ↦ seedExpect_nonneg _)]
    exact pmfExpect_le_of_le_const (fun _ ↦ seedExpect_nonneg _) fun _ ↦
      seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _
  rw [hcomm, pmfExpect_coinPMF hd x hu zero_le_one hg_bdd]
  congr 2; ext i; dsimp [g, D]
  rw [pmfExpect_samplePMF_coinPMF_seedExpect_labelLoss hd x A n u i true,
    pmfExpect_samplePMF_coinPMF_seedExpect_labelLoss hd x A n u i false]; simp

/-- Exact clean excess error of learner $\mathcal{A}$ under $\mathcal{D}_u$ ($u \in I^d$) when
$\mathcal{H}$ shatters the range of $x : \mathrm{Fin}\,d \hookrightarrow X$. -/
theorem cleanExcessError_coinPMF_eq {X : Type*} {H : Set (X → Bool)} {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d ↪ X) (hshat : Shatters H (Set.range x)) {u : Fin d → ℝ} (hu : u ∈ BiasCube d)
    (A : RandomizedLearner X) (n : ℕ) :
    cleanExcessError H (coinPMF hd x u) A n =
      (d : ℝ)⁻¹ * ∑ i : Fin d,
        (((1 / 2 + u i) * (1 / 2 - learnerBiasMap hd x A n u i) +
            (1 / 2 - u i) * (1 / 2 + learnerBiasMap hd x A n u i)) -
          min (1 / 2 - u i) (1 / 2 + u i)) := by
  rw [cleanExcessError_def, learnerLoss_coinPMF_eq hd x hu A n,
    optLoss_coinPMF_eq hd x hshat hu, ← mul_sub, ← Finset.sum_sub_distrib]

private def pairEmb {X : Type*} {d : ℕ} (x : Fin d ↪ X) : (Fin d × Bool) ↪ (X × Bool) where
  toFun p := (x p.1, p.2)
  inj' := by
    rintro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ h; simp only [Prod.mk.injEq] at h
    exact Prod.ext (x.injective h.1) h.2

@[simp] private lemma pairEmb_apply {X : Type*} {d : ℕ} (x : Fin d ↪ X) (p : Fin d × Bool) :
    pairEmb x p = (x p.1, p.2) := rfl

private def sampleEmb {X : Type*} {d : ℕ} (x : Fin d ↪ X) (n : ℕ) :
    (Fin n → Fin d × Bool) ↪ (Fin n → X × Bool) where
  toFun W k := pairEmb x (W k)
  inj' _ _ h := funext fun k ↦ (pairEmb x).injective (congrFun h k)

private def coinOneWeight (d : ℕ) (u : Fin d → ℝ) (p : Fin d × Bool) : ℝ :=
  (d : ℝ)⁻¹ * (if p.2 then 1 / 2 + u p.1 else 1 / 2 - u p.1)

private lemma coinOneWeight_nonneg {d : ℕ} {u : Fin d → ℝ} (hu : u ∈ BiasCube d)
    (p : Fin d × Bool) : 0 ≤ coinOneWeight d u p := by
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) ?_
  have hp := hu p.1; cases p.2 <;> simp <;> linarith [hp.1, hp.2]

private lemma sum_coinOneWeight {d : ℕ} (hd : 1 ≤ d) (u : Fin d → ℝ) :
    ∑ p : Fin d × Bool, coinOneWeight d u p = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [Fintype.sum_prod_type]
  have hrow : ∀ j : Fin d, ∑ y : Bool, coinOneWeight d u (j, y) = (d : ℝ)⁻¹ := fun j ↦ by
    rw [Fintype.sum_bool]; dsimp [coinOneWeight]; ring
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hd_pos.ne'

private lemma pmf_toReal_eq_pmfExpect_ite {α : Type*} [DecidableEq α] (D : PMF α) (a₀ : α) :
    (D a₀).toReal = pmfExpect D (fun a ↦ if a = a₀ then 1 else 0) := by
  rw [pmfExpect_def, tsum_eq_single a₀ (fun a ha ↦ by simp [ha])]; simp

private lemma coinPMF_eq_zero_of_notMem_map_pairEmb {X : Type*} {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d ↪ X) (u : Fin d → ℝ) {z : X × Bool}
    (hz : z ∉ (Finset.univ : Finset (Fin d × Bool)).map (pairEmb x)) : coinPMF hd x u z = 0 := by
  classical
  have hne : ∀ (j : Fin d) (y : Bool), (x j, y) ≠ z := fun j y hEq ↦
    hz (Finset.mem_map.mpr ⟨(j, y), Finset.mem_univ _, hEq⟩)
  have htoReal : (coinPMF hd x u z).toReal = 0 := by
    rw [pmf_toReal_eq_pmfExpect_ite, pmfExpect_coinPMF_clamp hd x u zero_le_one
      (fun _ ↦ by split_ifs <;> norm_num)]; simp [hne]
  have htop : coinPMF hd x u z ≠ ⊤ :=
    ne_top_of_tsum_ne_top (by rw [(coinPMF hd x u).tsum_coe]; exact ENNReal.one_ne_top) z
  exact ((ENNReal.toReal_eq_zero_iff _).mp htoReal).resolve_right htop

private lemma coinPMF_toReal_pairEmb {X : Type*} {d : ℕ} (hd : 1 ≤ d) (x : Fin d ↪ X)
    {u : Fin d → ℝ} (hu : u ∈ BiasCube d) (p : Fin d × Bool) :
    (coinPMF hd x u (pairEmb x p)).toReal = coinOneWeight d u p := by
  classical
  rw [pmf_toReal_eq_pmfExpect_ite, pmfExpect_coinPMF hd x hu zero_le_one
    (fun _ ↦ by split_ifs <;> norm_num),
    Finset.sum_eq_single p.1 (fun j _ hj ↦ by simp [x.injective.ne hj])
      (fun hp ↦ (hp (Finset.mem_univ p.1)).elim)]
  dsimp [coinOneWeight]; congr 1; rcases p with ⟨i, y⟩; cases y <;> simp

private lemma pmfExpect_samplePMF_coinPMF_eq_sum {X : Type*} {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d ↪ X) {u : Fin d → ℝ} (hu : u ∈ BiasCube d) (n : ℕ) (g : (Fin n → X × Bool) → ℝ) :
    pmfExpect (samplePMF (coinPMF hd x u) n) g =
      ∑ W : Fin n → Fin d × Bool,
        (∏ k : Fin n, coinOneWeight d u (W k)) * g (sampleEmb x n W) := by
  let Supp := (Finset.univ : Finset (Fin n → Fin d × Bool)).map (sampleEmb x n)
  have hsupp : ∀ S ∉ Supp, samplePMF (coinPMF hd x u) n S = 0 := fun S hS ↦ by
    have hex : ∃ k : Fin n, S k ∉ (Finset.univ : Finset (Fin d × Bool)).map (pairEmb x) := by
      by_contra hall; push Not at hall
      choose W hW using fun k : Fin n ↦ Finset.mem_map.mp (hall k)
      exact hS (Finset.mem_map.mpr ⟨W, Finset.mem_univ _, funext fun k ↦ (hW k).2⟩)
    obtain ⟨k, hk⟩ := hex; rw [samplePMF_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (coinPMF_eq_zero_of_notMem_map_pairEmb hd x u hk)
  rw [pmfExpect_eq_sum_of_support_subset (samplePMF (coinPMF hd x u) n) Supp hsupp, Finset.sum_map]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [samplePMF_apply, ENNReal.toReal_prod]
  exact congrArg (· * g (sampleEmb x n W))
    (Finset.prod_congr rfl fun k _ ↦ coinPMF_toReal_pairEmb hd x hu (W k))

private lemma learnerBiasMap_coord_diff_le_three_quarters {X : Type*} {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d ↪ X) (A : RandomizedLearner X) {n : ℕ} {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 4)
    (hδ_rate : 4 * (n : ℝ) * δ ^ 2 / (d : ℝ) ≤ 1 / 4)
    {u₀ : Fin d → ℝ} (hu₀ : u₀ ∈ BiasCube d) (i : Fin d) :
    learnerBiasMap hd x A n (Function.update u₀ i δ) i -
      learnerBiasMap hd x A n (Function.update u₀ i (-δ)) i ≤ 3 / 4 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let uPos : Fin d → ℝ := Function.update u₀ i δ
  let uNeg : Fin d → ℝ := Function.update u₀ i (-δ)
  have huPos : uPos ∈ BiasCube d := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp [uPos, mem_biasInterval_iff]; constructor <;> linarith
    · simpa [uPos, hj] using hu₀ j
  have huNeg : uNeg ∈ BiasCube d := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp [uNeg, mem_biasInterval_iff]; constructor <;> linarith
    · simpa [uNeg, hj] using hu₀ j
  let p₁ := coinOneWeight d uPos; let q₁ := coinOneWeight d uNeg
  let p (W : Fin n → Fin d × Bool) : ℝ := ∏ k : Fin n, p₁ (W k)
  let q (W : Fin n → Fin d × Bool) : ℝ := ∏ k : Fin n, q₁ (W k)
  have hp₁_nn : ∀ a, 0 ≤ p₁ a := coinOneWeight_nonneg huPos
  have hq₁_nn : ∀ a, 0 ≤ q₁ a := coinOneWeight_nonneg huNeg
  have hp_nn : ∀ W, 0 ≤ p W := fun W ↦ Finset.prod_nonneg fun k _ ↦ hp₁_nn (W k)
  have hq_nn : ∀ W, 0 ≤ q W := fun W ↦ Finset.prod_nonneg fun k _ ↦ hq₁_nn (W k)
  have hp_sum : ∑ W, p W = 1 := by rw [← Fintype.sum_pow, sum_coinOneWeight hd uPos, one_pow]
  have hq_sum : ∑ W, q W = 1 := by rw [← Fintype.sum_pow, sum_coinOneWeight hd uNeg, one_pow]
  let H₁ : ℝ := ∑ a : Fin d × Bool, √(p₁ a * q₁ a)
  let Hn : ℝ := ∑ W : Fin n → Fin d × Bool, √(p W * q W)
  have hHn_eq : Hn = H₁ ^ n := by
    dsimp [Hn, H₁, p, q]; rw [Fintype.sum_pow]
    exact Finset.sum_congr rfl fun W _ ↦ by
      rw [← Finset.prod_mul_distrib,
        Real.sqrt_prod Finset.univ fun k _ ↦ mul_nonneg (hp₁_nn (W k)) (hq₁_nn (W k))]
  have hH₁_ge : 1 - 4 * δ ^ 2 / (d : ℝ) ≤ H₁ := by
    dsimp [H₁]; rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have h4δ_le : 4 * δ ^ 2 ≤ 1 := by nlinarith
    have hsqrt_1_4δ : 1 - 4 * δ ^ 2 ≤ √(1 - 4 * δ ^ 2) := Real.le_sqrt_of_sq_le
      (by nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr h4δ_le)])
    have h_at_i : ∑ y : Bool, √(p₁ (i, y) * q₁ (i, y)) = (d : ℝ)⁻¹ * √(1 - 4 * δ ^ 2) := by
      rw [Fintype.sum_bool]; dsimp [p₁, q₁, coinOneWeight, uPos, uNeg]
      simp only [Function.update_self]
      have ht : (d : ℝ)⁻¹ * (1 / 2 + δ) * ((d : ℝ)⁻¹ * (1 / 2 + -δ)) =
          ((d : ℝ)⁻¹ * (1 / 2)) ^ 2 * (1 - 4 * δ ^ 2) := by ring
      have hf : (d : ℝ)⁻¹ * (1 / 2 - δ) * ((d : ℝ)⁻¹ * (1 / 2 - -δ)) =
          ((d : ℝ)⁻¹ * (1 / 2)) ^ 2 * (1 - 4 * δ ^ 2) := by ring
      have hhalf_nn : 0 ≤ (d : ℝ)⁻¹ * (1 / 2) := by positivity
      rw [ht, hf, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hhalf_nn]; ring
    have h_ne_i : ∀ j ∈ Finset.univ.erase i,
        ∑ y : Bool, √(p₁ (j, y) * q₁ (j, y)) = (d : ℝ)⁻¹ := fun j hj ↦ by
      have hj_ne : j ≠ i := Finset.ne_of_mem_erase hj; rw [Fintype.sum_bool]
      have hp_eq : ∀ y, p₁ (j, y) = coinOneWeight d u₀ (j, y) := fun y ↦ by
        cases y <;> simp [p₁, coinOneWeight, uPos, hj_ne]
      have hq_eq : ∀ y, q₁ (j, y) = coinOneWeight d u₀ (j, y) := fun y ↦ by
        cases y <;> simp [q₁, coinOneWeight, uNeg, hj_ne]
      rw [hp_eq true, hq_eq true, hp_eq false, hq_eq false,
        Real.sqrt_mul_self (coinOneWeight_nonneg hu₀ (j, true)),
        Real.sqrt_mul_self (coinOneWeight_nonneg hu₀ (j, false))]; dsimp [coinOneWeight]; ring
    rw [h_at_i, Finset.sum_congr rfl h_ne_i, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]
    have h_i_ge := mul_le_mul_of_nonneg_left hsqrt_1_4δ (inv_nonneg.mpr hd_pos.le)
    have hcomb : (d : ℝ)⁻¹ * (1 - 4 * δ ^ 2) + ((d : ℝ) - 1) * (d : ℝ)⁻¹ =
        1 - 4 * δ ^ 2 / (d : ℝ) := by field_simp [hd_pos.ne']; ring
    linarith
  have hHn_ge : (3 : ℝ) / 4 ≤ Hn := by
    have hle1 : 4 * δ ^ 2 / (d : ℝ) ≤ 1 := by
      rw [div_le_one hd_pos]; have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    have hbern := one_add_mul_le_pow (by linarith : -2 ≤ -(4 * δ ^ 2 / (d : ℝ))) n
    rw [← sub_eq_add_neg] at hbern
    have hpow_mono := pow_le_pow_left₀ (by linarith) hH₁_ge n
    rw [hHn_eq]
    have hrew : 1 + (n : ℝ) * -(4 * δ ^ 2 / (d : ℝ)) = 1 - 4 * (n : ℝ) * δ ^ 2 / (d : ℝ) := by ring
    linarith
  have hHn_nn : 0 ≤ Hn := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have htv_sq : (∑ W, |p W - q W|) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun W ↦ |p W - q W|) (f := fun W ↦ (√(p W) - √(q W)) ^ 2)
      (g := fun W ↦ (√(p W) + √(q W)) ^ 2) (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ sq_nonneg _)
      (fun W _ ↦ by
        rw [sq_abs, ← mul_pow, (by nlinarith [Real.sq_sqrt (hp_nn W), Real.sq_sqrt (hq_nn W)] :
          (√(p W) - √(q W)) * (√(p W) + √(q W)) = p W - q W)])
    have hsum_minus : (∑ W, (√(p W) - √(q W)) ^ 2) = 2 - 2 * Hn := by
      have hpt : ∀ W, (√(p W) - √(q W)) ^ 2 = p W + q W - 2 * √(p W * q W) := fun W ↦ by
        rw [Real.sqrt_mul (hp_nn W)]; nlinarith [Real.sq_sqrt (hp_nn W), Real.sq_sqrt (hq_nn W)]
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hp_sum, hq_sum]; dsimp [Hn]; ring
    have hsum_plus : (∑ W, (√(p W) + √(q W)) ^ 2) = 2 + 2 * Hn := by
      have hpt : ∀ W, (√(p W) + √(q W)) ^ 2 = p W + q W + 2 * √(p W * q W) := fun W ↦ by
        rw [Real.sqrt_mul (hp_nn W)]; nlinarith [Real.sq_sqrt (hp_nn W), Real.sq_sqrt (hq_nn W)]
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, hq_sum]; dsimp [Hn]; ring
    rw [hsum_minus, hsum_plus] at hcs; nlinarith
  have htv_le : ∑ W, |p W - q W| ≤ 3 / 2 := by
    have htv_nn : 0 ≤ ∑ W, |p W - q W| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _; nlinarith
  have hdiff_eq : learnerBiasMap hd x A n uPos i - learnerBiasMap hd x A n uNeg i =
      ∑ W, (p W - q W) * (A.marginal (sampleEmb x n W) (x i) - 1 / 2) := by
    rw [learnerBiasMap_def, learnerBiasMap_def,
      pmfExpect_samplePMF_coinPMF_eq_sum hd x huPos n,
      pmfExpect_samplePMF_coinPMF_eq_sum hd x huNeg n]
    change (∑ W, p W * A.marginal (sampleEmb x n W) (x i) - 1 / 2) -
        (∑ W, q W * A.marginal (sampleEmb x n W) (x i) - 1 / 2) = _
    have hrew : (∑ W, p W * A.marginal (sampleEmb x n W) (x i) - 1 / 2) -
        (∑ W, q W * A.marginal (sampleEmb x n W) (x i) - 1 / 2) =
        (∑ W, p W * A.marginal (sampleEmb x n W) (x i) - (∑ W, p W) * (1 / 2)) -
        (∑ W, q W * A.marginal (sampleEmb x n W) (x i) - (∑ W, q W) * (1 / 2)) := by
      rw [hp_sum, hq_sum]; ring
    rw [hrew, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiff_eq]
  calc ∑ W, (p W - q W) * (A.marginal (sampleEmb x n W) (x i) - 1 / 2)
    _ ≤ ∑ W, |(p W - q W) * (A.marginal (sampleEmb x n W) (x i) - 1 / 2)| :=
        Finset.sum_le_sum fun _ _ ↦ le_abs_self _
    _ ≤ ∑ W, |p W - q W| * (1 / 2) := Finset.sum_le_sum fun W _ ↦ by
        rw [abs_mul]
        have hm := marginal_mem_Icc A (sampleEmb x n W) (x i)
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩)
          (abs_nonneg _)
    _ = (∑ W, |p W - q W|) * (1 / 2) := (Finset.sum_mul _ _ _).symm
    _ ≤ 3 / 4 := by linarith

/-- **Clean agnostic PAC lower bound**: for `HasVCDim H d` ($d \ge 1$), learner $\mathcal{A}$, and
$n > 0$, some distribution $\mathcal{D}$ forces $\mathtt{excess}_{\mathcal{H}, \mathcal{D}}
(\mathcal{A}, n) \ge \min(\sqrt{d / n}, 1) / 16$. -/
theorem exists_cleanExcessError_ge_min_sqrt_div {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) (hd : 1 ≤ d) (A : RandomizedLearner X) {n : ℕ} (hn : 0 < n) :
    ∃ D : PMF (X × Bool), min (√((d : ℝ) / (n : ℝ))) 1 / 16 ≤ cleanExcessError H D A n := by
  obtain ⟨x, hshat⟩ := hvc.exists_embedding_shatters
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let δ : ℝ := min (√((d : ℝ) / (n : ℝ))) 1 / 4
  have hmin_pos : 0 < min (√((d : ℝ) / (n : ℝ))) 1 :=
    lt_min (Real.sqrt_pos.mpr (div_pos hd_pos hn_pos)) zero_lt_one
  have hδ₀ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 / 4 := by dsimp [δ]; linarith [min_le_right (√((d : ℝ) / (n : ℝ))) 1]
  have hδ_rate : 4 * (n : ℝ) * δ ^ 2 / (d : ℝ) ≤ 1 / 4 := by
    have hδ_le_sqrt : δ ≤ √((d : ℝ) / (n : ℝ)) / 4 := by
      dsimp [δ]; linarith [min_le_left (√((d : ℝ) / (n : ℝ))) 1]
    have hsq_le : δ ^ 2 ≤ ((d : ℝ) / (n : ℝ)) / 16 :=
      (pow_le_pow_left₀ hδ₀.le hδ_le_sqrt 2).trans_eq (by
        rw [div_pow, Real.sq_sqrt (div_nonneg hd_pos.le hn_pos.le)]; ring)
    rw [div_le_iff₀ hd_pos]
    have hmul := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ 4 * (n : ℝ))
    have hcancel : 4 * (n : ℝ) * ((d : ℝ) / (n : ℝ) / 16) = 1 / 4 * (d : ℝ) := by
      field_simp [hn_pos.ne']; ring
    linarith
  let uVec (σ : Fin d → Bool) : Fin d → ℝ := fun i ↦ if σ i then δ else -δ
  have huVec : ∀ σ : Fin d → Bool, uVec σ ∈ BiasCube d := fun σ i ↦ by
    dsimp [uVec]; cases σ i <;> simp [mem_biasInterval_iff] <;> constructor <;> linarith
  let F := learnerBiasMap hd x A n
  let g (i : Fin d) (σ : Fin d → Bool) : ℝ :=
    if σ i then 1 / 2 - F (uVec σ) i else 1 / 2 + F (uVec σ) i
  have hclean_eq : ∀ σ : Fin d → Bool,
      cleanExcessError H (coinPMF hd x (uVec σ)) A n =
        2 * δ * (d : ℝ)⁻¹ * ∑ i : Fin d, g i σ := fun σ ↦ by
    rw [cleanExcessError_coinPMF_eq hd x hshat (huVec σ) A n, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [uVec, g, F]; cases σ i
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [min_eq_right (by linarith)]; ring
    · simp only [↓reduceIte]; rw [min_eq_left (by linarith)]; ring
  have hcoord_sum : ∀ i : Fin d, (2 : ℝ) ^ d * (1 / 8) ≤ ∑ σ : Fin d → Bool, g i σ := fun i ↦ by
    let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun σ ↦ Function.update σ i (!(σ i))
        invFun := fun σ ↦ Function.update σ i (!(σ i))
        left_inv := fun σ ↦ by ext j; by_cases hj : j = i <;> simp [hj]
        right_inv := fun σ ↦ by ext j; by_cases hj : j = i <;> simp [hj] }
    have hflip_sum : ∑ σ : Fin d → Bool, g i (flip σ) = ∑ σ : Fin d → Bool, g i σ :=
      Equiv.sum_comp flip (g i)
    have hpair_ge : ∀ σ : Fin d → Bool, 1 / 4 ≤ g i σ + g i (flip σ) := fun σ ↦ by
      let σPos : Fin d → Bool := Function.update σ i true
      let σNeg : Fin d → Bool := Function.update σ i false
      have huPos_eq : uVec σPos = Function.update (uVec σ) i δ := by
        ext j; by_cases hj : j = i <;> simp [uVec, σPos, hj]
      have huNeg_eq : uVec σNeg = Function.update (uVec σ) i (-δ) := by
        ext j; by_cases hj : j = i <;> simp [uVec, σNeg, hj]
      have hdiff_le : F (uVec σPos) i - F (uVec σNeg) i ≤ 3 / 4 := by
        rw [huPos_eq, huNeg_eq]
        exact learnerBiasMap_coord_diff_le_three_quarters hd x A hδ₀ hδ₁ hδ_rate (huVec σ) i
      have hpair_eq : g i σ + g i (flip σ) = 1 - (F (uVec σPos) i - F (uVec σNeg) i) := by
        cases hσi : σ i
        · have h1 : σ = σNeg := by ext j; by_cases hj : j = i <;> simp [σNeg, hj, hσi]
          have h2 : flip σ = σPos := by ext j; by_cases hj : j = i <;> simp [flip, σPos, hj, hσi]
          rw [h2, h1]; dsimp [g, σNeg, σPos]
          simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]; ring
        · have h1 : σ = σPos := by ext j; by_cases hj : j = i <;> simp [σPos, hj, hσi]
          have h2 : flip σ = σNeg := by ext j; by_cases hj : j = i <;> simp [flip, σNeg, hj, hσi]
          rw [h2, h1]; dsimp [g, σNeg, σPos]
          simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]; ring
      linarith
    have hsum_pair : (2 : ℝ) ^ d * (1 / 4) ≤ ∑ σ : Fin d → Bool, (g i σ + g i (flip σ)) := by
      calc (2 : ℝ) ^ d * (1 / 4) = ∑ _σ : Fin d → Bool, (1 / 4 : ℝ) := by simp
        _ ≤ ∑ σ : Fin d → Bool, (g i σ + g i (flip σ)) := Finset.sum_le_sum fun σ _ ↦ hpair_ge σ
    rw [Finset.sum_add_distrib, hflip_sum] at hsum_pair; linarith
  have htotal_ge : (2 : ℝ) ^ d * (min (√((d : ℝ) / (n : ℝ))) 1 / 16) ≤
      ∑ σ : Fin d → Bool, cleanExcessError H (coinPMF hd x (uVec σ)) A n := by
    simp_rw [hclean_eq, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hsum_d : (d : ℝ) * ((2 : ℝ) ^ d * (1 / 8)) ≤ ∑ i : Fin d, ∑ σ : Fin d → Bool, g i σ := by
      calc (d : ℝ) * ((2 : ℝ) ^ d * (1 / 8)) = ∑ _i : Fin d, (2 : ℝ) ^ d * (1 / 8) := by simp
        _ ≤ ∑ i : Fin d, ∑ σ : Fin d → Bool, g i σ := Finset.sum_le_sum fun i _ ↦ hcoord_sum i
    have hmul := mul_le_mul_of_nonneg_left hsum_d (by positivity : 0 ≤ 2 * δ * (d : ℝ)⁻¹)
    have hcancel : 2 * δ * (d : ℝ)⁻¹ * ((d : ℝ) * ((2 : ℝ) ^ d * (1 / 8))) =
        (2 : ℝ) ^ d * (min (√((d : ℝ) / (n : ℝ))) 1 / 16) := by
      dsimp [δ]; field_simp [hd_pos.ne']; ring
    linarith
  by_contra hlt; push Not at hlt
  have hstrict : ∑ σ : Fin d → Bool, cleanExcessError H (coinPMF hd x (uVec σ)) A n <
      ∑ _σ : Fin d → Bool, min (√((d : ℝ) / (n : ℝ))) 1 / 16 :=
    Finset.sum_lt_sum_of_nonempty ⟨fun _ ↦ false, Finset.mem_univ _⟩
      fun σ _ ↦ hlt (coinPMF hd x (uVec σ))
  have hconst_sum : (∑ _σ : Fin d → Bool, min (√((d : ℝ) / (n : ℝ))) 1 / 16) =
      (2 : ℝ) ^ d * (min (√((d : ℝ) / (n : ℝ))) 1 / 16) := by simp
  linarith

/-- **Agnostic PAC lower bound under non-negative poisoning budget**: for `HasVCDim H d`
($d \ge 1$), learner $\mathcal{A}$, $\eta \ge 0$, and $n > 0$, some distribution $\mathcal{D}$
forces $\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) \ge
\min(\sqrt{d / n}, 1) / 16$. -/
theorem exists_excessError_ge_min_sqrt_div {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) (hd : 1 ≤ d) (A : RandomizedLearner X) {η : ℝ} (hη : 0 ≤ η)
    {n : ℕ} (hn : 0 < n) :
    ∃ D : PMF (X × Bool), min (√((d : ℝ) / (n : ℝ))) 1 / 16 ≤ excessError H D η A n := by
  obtain ⟨D, hD⟩ := exists_cleanExcessError_ge_min_sqrt_div hvc hd A hn
  have hle := learnerLoss_le_advLoss D hη A n
  exact ⟨D, hD.trans (by rw [cleanExcessError_def, excessError_def]; linarith)⟩

end Papers.arxiv_2506_03075
