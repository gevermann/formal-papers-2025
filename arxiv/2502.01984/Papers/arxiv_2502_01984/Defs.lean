module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samin Riasat, Hessam Mahdavifar, "Efficient
   Covering Using Reed--Solomon Codes", arXiv:2502.01984 (v1), https://arxiv.org/abs/2502.01984v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.SpherePacking

import Mathlib.Algebra.Polynomial.Roots

/-!
# Background Definitions and Covering Radius of Generalized Reed–Solomon Codes

This module formalizes the background definitions and properties of Reed–Solomon (`RS`) and
Generalized Reed–Solomon (`GRS`) codes, their covering radius $\rho(\mathcal{C}) = d - 1$, and
their average covering radius $\bar{\rho}(\mathcal{C})$ from Section II
of Samin Riasat and Hessam Mahdavifar, *"Efficient Covering Using Reed--Solomon Codes"*,
`arXiv:2502.01984v1`.

## Main declarations

* `Papers.arxiv_2502_01984.messageSpace`: the message polynomial space
  $\mathcal{F}(k, q) = \{f \in \mathbb{F}_q[X] : \deg(f) \le k\}$, with
  `messageSpace_sub_one` identifying $\mathcal{F}(k - 1, q)$ with `Polynomial.degreeLT F k`
  for `1 ≤ k`.
* `Papers.arxiv_2502_01984.rsEncode`, `Papers.arxiv_2502_01984.grsEncode`: Reed–Solomon and
  Generalized Reed–Solomon encoding maps backed by `TauCeti.grsEvalLinearMap`, together with their
  ranges `TauCeti.reedSolomonCode` and `TauCeti.grsCode` and MDS properties.
* `Papers.arxiv_2502_01984.grsMinDist`, `Papers.arxiv_2502_01984.coveringRadius_grsCode`:
  the exact minimum distance $d = n - k + 1$ and exact covering radius
  $\rho(\mathrm{GRS}) = n - k = d - 1$ for every $[n, k, d]_q$ GRS code with $1 \le k \le n$.
* `Papers.arxiv_2502_01984.avgCoveringRadius`,
  `Papers.arxiv_2502_01984.avgCoveringRadius_nonneg`,
  `Papers.arxiv_2502_01984.avgCoveringRadius_le_coveringRadius`: the uniform-input average
  covering radius $\bar{\rho}(\mathcal{C})$ and its basic bounds.

## Source correspondence

* `isit.tex`, `arXiv:2502.01984v1`:
  * `\label{sec:background}`: `messageSpace`, `grsMinDist`
  * `\label{eq:rs}`: `rsEncode`
  * `\label{eq:grs}`: `grsEncode`
  * `\label{eq:rho}`: `TauCeti.coveringRadius`, `coveringRadius_grsCode`
  * `\label{eq:rhobar}`: `avgCoveringRadius`

## Formalization Notes

None in this module; see `Papers/arxiv_2502_01984/Errata.lean` and
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Finset Polynomial

namespace Papers.arxiv_2502_01984

/-! ### Message polynomial space and Reed–Solomon / GRS encodings -/

section Encoding

variable {F ι : Type*}

/-- The message polynomial space $\mathcal{F}(k, q) = \{f \in F[X] : \deg(f) \le k\}$, realized
via `Polynomial.degreeLT F (k + 1)`. -/
def messageSpace (F : Type*) [Semiring F] (k : ℕ) : Submodule F F[X] :=
  Polynomial.degreeLT F (k + 1)

/-- Definitional expansion of `messageSpace`. -/
theorem messageSpace_def (F : Type*) [Semiring F] (k : ℕ) :
    messageSpace F k = Polynomial.degreeLT F (k + 1) := (rfl)

/-- Membership in `messageSpace F k` means having polynomial degree at most `k`. -/
@[simp, grind =]
theorem mem_messageSpace_iff [Semiring F] {k : ℕ} {f : F[X]} :
    f ∈ messageSpace F k ↔ f.degree ≤ (k : WithBot ℕ) := by
  rw [messageSpace_def, Polynomial.mem_degreeLT]
  cases hd : f.degree with
  | bot => simp
  | coe d =>
    exact WithBot.coe_lt_coe.trans (Nat.lt_succ_iff.trans WithBot.coe_le_coe.symm)

/-- For `1 ≤ k`, the dimension-`k` message space $\mathcal{F}(k - 1, q)$ coincides with
`Polynomial.degreeLT F k`. -/
theorem messageSpace_sub_one (F : Type*) [Semiring F] {k : ℕ} (hk : 1 ≤ k) :
    messageSpace F (k - 1) = Polynomial.degreeLT F k := by
  rw [messageSpace_def, Nat.sub_add_cancel hk]

/-- Reed–Solomon encoding map $\mathrm{RS}(f) = (f(\alpha_i))_{i \in \iota}$ on
`Polynomial.degreeLT F k`, backed by `TauCeti.grsEvalLinearMap α 1 k`. -/
def rsEncode [Field F] (α : ι → F) (k : ℕ) : Polynomial.degreeLT F k →ₗ[F] (ι → F) :=
  TauCeti.grsEvalLinearMap α 1 k

/-- Definitional expansion of `rsEncode`. -/
theorem rsEncode_def [Field F] (α : ι → F) (k : ℕ) :
    rsEncode α k = TauCeti.grsEvalLinearMap α 1 k := (rfl)

/-- Pointwise evaluation of `rsEncode α k`. -/
@[simp, grind =]
theorem rsEncode_apply [Field F] (α : ι → F) (k : ℕ) (f : Polynomial.degreeLT F k) (i : ι) :
    rsEncode α k f i = f.1.eval (α i) := by
  simp [rsEncode_def]

/-- Generalized Reed–Solomon encoding map $\mathrm{GRS}(f) = (v_i f(\alpha_i))_{i \in \iota}$ on
`Polynomial.degreeLT F k`, backed by `TauCeti.grsEvalLinearMap α v k`. -/
def grsEncode [Field F] (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    Polynomial.degreeLT F k →ₗ[F] (ι → F) :=
  TauCeti.grsEvalLinearMap α v k

/-- Definitional expansion of `grsEncode`. -/
theorem grsEncode_def [Field F] (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    grsEncode α v k = TauCeti.grsEvalLinearMap α v k := (rfl)

/-- Pointwise evaluation of `grsEncode α v k`. -/
@[simp, grind =]
theorem grsEncode_apply [Field F] (α : ι → F) (v : ι → Fˣ) (k : ℕ)
    (f : Polynomial.degreeLT F k) (i : ι) :
    grsEncode α v k f i = (v i : F) * f.1.eval (α i) :=
  TauCeti.grsEvalLinearMap_apply α v k f i

/-- When all multipliers equal `1`, `grsEncode` reduces to `rsEncode`. -/
@[simp]
theorem grsEncode_one_eq_rsEncode [Field F] (α : ι → F) (k : ℕ) :
    grsEncode α 1 k = rsEncode α k := (rfl)

/-- The image of `grsEncode α v k` is the canonical GRS code `TauCeti.grsCode α v k`. -/
@[simp]
theorem range_grsEncode_eq_grsCode [Field F] (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    LinearMap.range (grsEncode α v k) = TauCeti.grsCode α v k :=
  (TauCeti.grsCode_def α v k).symm

/-- The image of `rsEncode α k` is the canonical RS code `TauCeti.reedSolomonCode α k`. -/
@[simp]
theorem range_rsEncode_eq_reedSolomonCode [Field F] (α : ι → F) (k : ℕ) :
    LinearMap.range (rsEncode α k) = TauCeti.reedSolomonCode α k := by
  rw [rsEncode_def, ← TauCeti.grsCode_def, ← TauCeti.reedSolomonCode_def]

end Encoding

/-! ### Minimum distance, exact covering radius of GRS codes, and average covering radius -/

section CoveringRadius

/-- The MDS minimum distance parameter $d := n - k + 1$ of an $[n, k, d]_q$ code. -/
def grsMinDist (n k : ℕ) : ℕ :=
  n - k + 1

/-- Definitional expansion of `grsMinDist`. -/
theorem grsMinDist_def (n k : ℕ) : grsMinDist n k = n - k + 1 := (rfl)

/-- Whenever `k ≤ n`, `grsMinDist n k ≥ 1`. -/
theorem one_le_grsMinDist {n k : ℕ} (_hk : k ≤ n) : 1 ≤ grsMinDist n k := by
  rw [grsMinDist_def]
  omega

/-- For `1 ≤ k ≤ Fintype.card ι` and injective `α`, `TauCeti.grsCode α v k` has minimum Hamming
distance `grsMinDist (Fintype.card ι) k = Fintype.card ι - k + 1`. -/
theorem hammingMinDist_grsCode_eq {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    (TauCeti.grsCode α v k : Set (ι → F)).hammingMinDist = grsMinDist (Fintype.card ι) k :=
  TauCeti.hammingMinDist_grsCode hα v hk1 hk

/-- **Exact covering radius of a Generalized Reed–Solomon code**: for any finite field `F`, finite
coordinate set `ι` of size `n = Fintype.card ι`, injective evaluation locus `α : ι → F`, nonzero
multipliers `v : ι → Fˣ`, and `1 ≤ k ≤ n`, the covering radius of `TauCeti.grsCode α v k` equals
`Fintype.card ι - k = grsMinDist (Fintype.card ι) k - 1`. -/
theorem coveringRadius_grsCode {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (_hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    TauCeti.coveringRadius (TauCeti.grsCode α v k : Set (ι → F)) = Fintype.card ι - k := by
  classical
  have hle : TauCeti.coveringRadius (TauCeti.grsCode α v k : Set (ι → F)) ≤ Fintype.card ι - k := by
    have hred := TauCeti.LinearCode.coveringRadius_le_card_sub_finrank (TauCeti.grsCode α v k)
    rwa [TauCeti.finrank_grsCode hα v hk] at hred
  refine le_antisymm hle ?_
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hk
  let pHole : F[X] := ∏ i ∈ S, (X - Polynomial.C (α i))
  have hpHole_monic : pHole.Monic :=
    Polynomial.monic_prod_of_monic S _ fun i _ ↦ Polynomial.monic_X_sub_C (α i)
  have hpHole_ne : pHole ≠ 0 := hpHole_monic.ne_zero
  have hpHole_deg : pHole.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (α i)]
    simp [hScard]
  let y : ι → F := fun i ↦ (v i : F) * pHole.eval (α i)
  have hy_inf : Fintype.card ι - k ≤
      TauCeti.hammingDistInf y (TauCeti.grsCode α v k : Set (ι → F)) := by
    have hne_code : (TauCeti.grsCode α v k : Set (ι → F)).Nonempty :=
      ⟨0, (TauCeti.grsCode α v k).zero_mem⟩
    obtain ⟨c, hcC, hdist_eq⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf y hne_code
    rw [← hdist_eq]
    obtain ⟨f, hf, hfc⟩ := TauCeti.mem_grsCode.mp hcC
    let qDiff : F[X] := pHole - f
    have hf_lt : f.degree < pHole.degree := by
      rw [Polynomial.degree_eq_natDegree hpHole_ne, hpHole_deg]
      exact Polynomial.mem_degreeLT.mp hf
    have hqDiff_deg : qDiff.degree = pHole.degree :=
      Polynomial.degree_sub_eq_left_of_degree_lt hf_lt
    have hqDiff_ne : qDiff ≠ 0 := by
      intro h0
      rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hpHole_ne] at hqDiff_deg
      exact absurd hqDiff_deg (by simp)
    have hqDiff_natDeg : qDiff.natDegree = k := by
      have h1 := hqDiff_deg
      rw [Polynomial.degree_eq_natDegree hqDiff_ne, Polynomial.degree_eq_natDegree hpHole_ne] at h1
      exact (WithBot.coe_injective h1).trans hpHole_deg
    let agreeSet : Finset ι := Finset.univ.filter fun i ↦ y i = c i
    have hagree_img : Finset.image α agreeSet ⊆ qDiff.roots.toFinset := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      have hyc : (v i : F) * pHole.eval (α i) = (v i : F) * f.eval (α i) := by
        simpa [y, agreeSet] using (Finset.mem_filter.mp hi).2.trans (hfc i).symm
      have heval : pHole.eval (α i) = f.eval (α i) := mul_left_cancel₀ (v i).ne_zero hyc
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hqDiff_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, heval, sub_self]
    have hagree_card : agreeSet.card ≤ k := by
      calc
        agreeSet.card = (Finset.image α agreeSet).card :=
          (Finset.card_image_of_injective agreeSet hα).symm
        _ ≤ qDiff.roots.toFinset.card := Finset.card_le_card hagree_img
        _ ≤ Multiset.card qDiff.roots := Multiset.toFinset_card_le _
        _ ≤ qDiff.natDegree := Polynomial.card_roots' qDiff
        _ = k := hqDiff_natDeg
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (fun i ↦ y i = c i)
    rw [Finset.card_univ] at hpart
    have hdist_card : hammingDist y c = (Finset.univ.filter fun i ↦ ¬ y i = c i).card := (rfl)
    change agreeSet.card + (Finset.univ.filter fun i ↦ ¬ y i = c i).card = Fintype.card ι at hpart
    rw [hdist_card]
    omega
  exact hy_inf.trans (TauCeti.hammingDistInf_le_coveringRadius
    ⟨0, (TauCeti.grsCode α v k).zero_mem⟩ y)

/-- The **average covering radius** $\bar{\rho}(\mathcal{C}) = \mathbb{E}_{y \in \alpha^\iota}
[\min_{c \in \mathcal{C}} d_{\mathrm{H}}(y, c)]$ of a code $\mathcal{C} \subseteq \alpha^\iota$
under the uniform distribution on $\alpha^\iota$. -/
def avgCoveringRadius {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (C : Set (ι → α)) : ℝ := by
  classical
  exact (∑ y : ι → α, (TauCeti.hammingDistInf y C : ℝ)) /
    (Fintype.card α : ℝ) ^ Fintype.card ι

/-- Definitional expansion of `avgCoveringRadius`. -/
theorem avgCoveringRadius_def {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (C : Set (ι → α)) :
    avgCoveringRadius C = by
      classical
      exact (∑ y : ι → α, (TauCeti.hammingDistInf y C : ℝ)) /
        (Fintype.card α : ℝ) ^ Fintype.card ι := (rfl)

/-- The average covering radius is always nonnegative. -/
theorem avgCoveringRadius_nonneg {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (C : Set (ι → α)) :
    0 ≤ avgCoveringRadius C := by
  classical
  rw [avgCoveringRadius_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)

/-- For a nonempty code `C` over a nonempty finite alphabet `α`, the average covering radius is
bounded above by the worst-case covering radius `TauCeti.coveringRadius C`. -/
theorem avgCoveringRadius_le_coveringRadius {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    [DecidableEq α] {C : Set (ι → α)} (hC : C.Nonempty) :
    avgCoveringRadius C ≤ (TauCeti.coveringRadius C : ℝ) := by
  classical
  rw [avgCoveringRadius_def]
  have hq_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ Fintype.card ι := by positivity
  rw [div_le_iff₀ hq_pos]
  calc
    ∑ y : ι → α, (TauCeti.hammingDistInf y C : ℝ)
      ≤ ∑ _y : ι → α, (TauCeti.coveringRadius C : ℝ) :=
        Finset.sum_le_sum fun y _ ↦
          Nat.cast_le.mpr (TauCeti.hammingDistInf_le_coveringRadius hC y)
    _ = (TauCeti.coveringRadius C : ℝ) * (Fintype.card α : ℝ) ^ Fintype.card ι := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, mul_comm]
        push_cast
        rfl

end CoveringRadius

end Papers.arxiv_2502_01984
