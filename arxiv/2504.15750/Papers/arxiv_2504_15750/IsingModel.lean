module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hulse, "Unique Bernoulli Gibbs states
   and g -measures", arXiv:2504.15750, https://arxiv.org/abs/2504.15750, DOI:
   https://doi.org/10.1017/etds.2026.10330. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15750.SpecificationSeq
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries

/-!
# One-Dimensional Long-Range Ising Model Comparisons

One-dimensional Ising pair potential on $\{-1, 1\}^{\mathbb{Z}}$ (`ℤ → Bool`), symmetric volumes
$\Lambda_{2k} = [-k, k]$ and $\Lambda_{2k+1} = [-k, k+1]$, specification sequence, exact lower and
upper ratio variation formulas, and regime comparisons between Ruelle's, Coelho–Quas's, Berbee's,
and Theorem 1.2's uniqueness criteria at $\alpha > 2$ and $\alpha = 2$.

## Main declarations (`Papers.arxiv_2504_15750.*`)

- `spinVal`, `isingPotential`, `powerLawJ`, `powerLawJ_summable`,
  `isingPotential_isSummablePotential`.
- `isingΛ`, `isingΛ_def`, `isingΛ_even`, `isingΛ_odd`, `isingSite`, `isingSite_bijective`,
  `isingΛ_eq_image_range`, `isingSpecSeq`, `isingSpecSeq_isContinuous`, `isingSpecSeq_isFor`.
- `ising_ratioInf_even`, `ising_ratioInf_odd`, `ising_ratioInf_le_at`, `ising_sInf_ratioInf`,
  `ising_ratioSup_Iic`, `ising_ratioSup_Ici`.
- `finsetDiam`, `ising_ruelle_coelhoQuas_summable_of_gt_two`,
  `ising_ruelle_coelhoQuas_not_summable_at_two`, `ising_berbee_diverges_at_two`,
  `ising_hyp3_holds_at_two`.

## Source correspondence (`main.tex`, Section 5, lines 1279–1330)

- Lines 1280–1285 (`\eqref{ising}`): `spinVal`, `isingPotential`, `powerLawJ`.
- Lines 1289–1303 (`\eqref{eq:li}`): `isingΛ`, `isingSite`, `isingSpecSeq`, `isingSpecSeq_isFor`.
- Lines 1304–1319: `ising_ratioInf_{even,odd,le_at}`, `ising_sInf_ratioInf`,
  `ising_ratioSup_{Iic,Ici}`.
- Lines 1320–1328: `finsetDiam`, `ising_ruelle_coelhoQuas_*`, `ising_berbee_diverges_at_two`,
  `ising_hyp3_holds_at_two`.
-/

public section

namespace Papers.arxiv_2504_15750

open MeasureTheory hiding cylinder
open ProbabilityTheory SymbolicDynamics.FullShift Set Filter Topology

/-! ### General sum and pair helpers -/
section Helpers
private lemma pair_min' {α : Type*} [LinearOrder α] (a b : α) :
    ({a, b} : Finset α).min' (Finset.insert_nonempty a {b}) = min a b := by
  rw [Finset.min'_insert a {b} (Finset.singleton_nonempty b), Finset.min'_singleton]
private lemma pair_max' {α : Type*} [LinearOrder α] (a b : α) :
    ({a, b} : Finset α).max' (Finset.insert_nonempty a {b}) = max a b := by
  rw [Finset.max'_insert a {b} (Finset.singleton_nonempty b), Finset.max'_singleton]
private lemma summable_sum_elim {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) : Summable (Sum.elim f g) :=
  (((Sum.inl_injective.summable_iff (f := Sum.elim f fun _ : β ↦ (0 : ℝ))
      fun x hx ↦ by cases x <;> simp_all).mp hf).add
    ((Sum.inr_injective.summable_iff (f := Sum.elim (fun _ : α ↦ (0 : ℝ)) g)
      fun x hx ↦ by cases x <;> simp_all).mp hg)).congr fun s ↦ by cases s <;> simp
private lemma tsum_sum_elim {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) :
    (∑' s, Sum.elim f g s) = (∑' a, f a) + ∑' b, g b := by
  have h1 := (Sum.inl_injective.summable_iff
    (f := Sum.elim f fun _ : β ↦ (0 : ℝ)) fun x hx ↦ by cases x <;> simp_all).mp hf
  have h2 := (Sum.inr_injective.summable_iff
    (f := Sum.elim (fun _ : α ↦ (0 : ℝ)) g) fun x hx ↦ by cases x <;> simp_all).mp hg
  rw [tsum_congr (fun s ↦ by cases s <;> simp : ∀ s, Sum.elim f g s =
      Sum.elim f (fun _ ↦ 0) s + Sum.elim (fun _ ↦ 0) g s), h1.tsum_add h2,
    ← Sum.inl_injective.tsum_eq (f := Sum.elim f (fun _ ↦ 0)) (fun x hx ↦ by
      cases x with | inl a => exact ⟨a, rfl⟩ | inr _ => exact (hx rfl).elim),
    ← Sum.inr_injective.tsum_eq (f := Sum.elim (fun _ ↦ 0) g) (fun x hx ↦ by
      cases x with | inl _ => exact (hx rfl).elim | inr b => exact ⟨b, rfl⟩)]; rfl
end Helpers

/-! ### Spin values, pair-interaction Ising potential, and power-law coupling -/
section IsingPotential
/-- Map a Boolean spin to $\{-1, 1\} \subset \mathbb{R}$. -/
def spinVal (b : Bool) : ℝ := if b then 1 else -1
/-- Definitional unfolding of `spinVal`. -/
theorem spinVal_def (b : Bool) : spinVal b = if b then 1 else -1 := by rfl
/-- `spinVal true = 1`. -/
@[simp] theorem spinVal_true : spinVal true = 1 := by rfl
/-- `spinVal false = -1`. -/
@[simp] theorem spinVal_false : spinVal false = -1 := by rfl
/-- Every spin value has absolute value $1$. -/
@[simp] theorem abs_spinVal (b : Bool) : |spinVal b| = 1 := by cases b <;> norm_num
/-- Every spin value squares to $1$. -/
@[simp] theorem spinVal_mul_spinVal_self (b : Bool) : spinVal b * spinVal b = 1 := by
  cases b <;> norm_num
/-- One-dimensional Ising pair-interaction potential
$\Phi_{\{i, j\}}(x) = -\frac{\beta}{2} J(|i - j|) x_i x_j$ on `ℤ → Bool`. -/
noncomputable def isingPotential (β : ℝ) (J : ℕ → ℝ) : InteractionPotential ℤ Bool where
  val Λ x :=
    if h : Λ.card = 2 then
      -(β / 2) * J (Λ.max' (Finset.card_pos.mp (by omega)) -
          Λ.min' (Finset.card_pos.mp (by omega))).toNat *
        spinVal (x (Λ.min' (Finset.card_pos.mp (by omega)))) *
        spinVal (x (Λ.max' (Finset.card_pos.mp (by omega))))
    else 0
  measurable Λ := by
    by_cases h : Λ.card = 2
    · have hne : Λ.Nonempty := Finset.card_pos.mp (by omega)
      have hm : ∀ k ∈ Λ, Measurable[cylinderEvents (Λ : Set ℤ)]
          (fun x : ℤ → Bool ↦ spinVal (x k)) := fun k hk ↦ (measurable_of_countable spinVal).comp
        (measurable_cylinderEvent_apply (X := fun _ : ℤ ↦ Bool) (Finset.mem_coe.mpr hk))
      convert ((measurable_const (a := -(β / 2) * J (Λ.max' hne - Λ.min' hne).toNat)).mul
        (hm _ (Finset.min'_mem Λ hne))).mul (hm _ (Finset.max'_mem Λ hne)) using 1; ext x; simp [h]
    · convert measurable_const (a := (0 : ℝ)) using 1; ext x; simp [h]
/-- Evaluation of `isingPotential` on a non-pair volume is zero. -/
theorem isingPotential_val_of_card_ne_two (β : ℝ) (J : ℕ → ℝ) {Λ : Finset ℤ} (h : Λ.card ≠ 2)
    (x : ℤ → Bool) : (isingPotential β J).val Λ x = 0 := by
  change (if _ : Λ.card = 2 then _ else 0) = 0; simp [h]
/-- Evaluation of `isingPotential` on an unordered pair `{i, j}` with `i ≠ j`. -/
theorem isingPotential_val_pair (β : ℝ) (J : ℕ → ℝ) {i j : ℤ} (hij : i ≠ j) (x : ℤ → Bool) :
    (isingPotential β J).val {i, j} x =
      -(β / 2) * J (i - j).natAbs * spinVal (x i) * spinVal (x j) := by
  have hcard : ({i, j} : Finset ℤ).card = 2 := Finset.card_pair hij
  change (if _ : ({i, j} : Finset ℤ).card = 2 then _ else 0) = _
  simp only [hcard, ↓reduceDIte, pair_min', pair_max']
  rcases le_total i j with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, show (j - i).toNat = (i - j).natAbs by omega]
  · rw [min_eq_right hle, max_eq_left hle, show (i - j).toNat = (i - j).natAbs by omega]; ring
/-- `isingPotential β J` is shift-invariant. -/
theorem isingPotential_isShiftInvariant (β : ℝ) (J : ℕ → ℝ) :
    (isingPotential β J).IsShiftInvariant := by
  rw [InteractionPotential.isShiftInvariant_iff]; intro i Λ x _
  by_cases hc : Λ.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    rw [show ({a, b} : Finset ℤ).map (Equiv.addLeft i).toEmbedding = {i + a, i + b} by ext k; simp,
      isingPotential_val_pair β J (by omega : i + a ≠ i + b), isingPotential_val_pair β J hab]
    simp only [shift_apply, show (i + a - (i + b)).natAbs = (a - b).natAbs by omega]
  · simp [isingPotential_val_of_card_ne_two, hc]
/-- `isingPotential β J` is reflection-invariant. -/
theorem isingPotential_isReflectionInvariant (β : ℝ) (J : ℕ → ℝ) :
    (isingPotential β J).IsReflectionInvariant := by
  rw [InteractionPotential.isReflectionInvariant_iff]; intro Λ x _
  by_cases hc : Λ.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    rw [show ({a, b} : Finset ℤ).map (Equiv.neg ℤ).toEmbedding = {-a, -b} by ext k; simp,
      isingPotential_val_pair β J (by omega : -a ≠ -b), isingPotential_val_pair β J hab,
      show (-a - -b).natAbs = (a - b).natAbs by omega]
  · simp [isingPotential_val_of_card_ne_two, hc]
/-- Uniform norm of `isingPotential` on a non-pair volume is zero. -/
theorem isingPotential_potNorm_of_card_ne_two (β : ℝ) (J : ℕ → ℝ) {Λ : Finset ℤ}
    (h : Λ.card ≠ 2) : (isingPotential β J).potNorm Λ = 0 :=
  le_antisymm ((isingPotential β J).potNorm_le_of_forall le_rfl fun x ↦ by
      rw [isingPotential_val_of_card_ne_two β J h x, abs_zero])
    ((isingPotential β J).potNorm_nonneg Λ)
/-- Uniform norm of `isingPotential` on an unordered pair `{i, j}` with `i ≠ j`. -/
theorem isingPotential_potNorm_pair (β : ℝ) (J : ℕ → ℝ) {i j : ℤ} (hij : i ≠ j) :
    (isingPotential β J).potNorm {i, j} = |β / 2 * J (i - j).natAbs| := by
  have habs : ∀ x : ℤ → Bool,
      |(isingPotential β J).val {i, j} x| = |β / 2 * J (i - j).natAbs| := fun x ↦ by
    rw [isingPotential_val_pair β J hij x]; simp only [abs_mul, abs_neg, abs_spinVal, mul_one]
  refine le_antisymm
    ((isingPotential β J).potNorm_le_of_forall (abs_nonneg _) fun x ↦ (habs x).le) ?_
  simpa [habs (fun _ ↦ true)] using (isingPotential β J).abs_val_le_potNorm {i, j} (fun _ ↦ true)
/-- Potential variation of `isingPotential` on a non-pair volume is zero. -/
theorem isingPotential_potVar_of_card_ne_two (β : ℝ) (J : ℕ → ℝ) {Λ : Finset ℤ}
    (h : Λ.card ≠ 2) : (isingPotential β J).potVar Λ = 0 :=
  le_antisymm ((isingPotential β J).potVar_le_of_forall le_rfl fun _ _ ↦ by
      simp [isingPotential_val_of_card_ne_two β J h])
    ((isingPotential β J).potVar_nonneg Λ)
/-- Potential variation of `isingPotential` on an unordered pair `{i, j}` with `i ≠ j`. -/
theorem isingPotential_potVar_pair (β : ℝ) (J : ℕ → ℝ) {i j : ℤ} (hij : i ≠ j) :
    (isingPotential β J).potVar {i, j} = |β * J (i - j).natAbs| := by
  refine le_antisymm ?_ ?_
  · calc (isingPotential β J).potVar {i, j}
        ≤ 2 * (isingPotential β J).potNorm {i, j} :=
          (isingPotential β J).potVar_le_two_mul_potNorm {i, j}
      _ = |β * J (i - j).natAbs| := by
          rw [isingPotential_potNorm_pair β J hij, show (2 : ℝ) = |(2 : ℝ)| by norm_num, ← abs_mul]
          congr 1; ring
  · have hle := (isingPotential β J).abs_sub_val_le_potVar {i, j} (fun _ ↦ true)
      (fun k ↦ decide (k = i))
    rw [isingPotential_val_pair β J hij, isingPotential_val_pair β J hij] at hle
    simp only [spinVal_true, decide_true, decide_eq_false hij.symm, spinVal_false] at hle
    rwa [show -(β / 2) * J (i - j).natAbs * 1 * 1 -
        -(β / 2) * J (i - j).natAbs * 1 * -1 = -(β * J (i - j).natAbs) by ring, abs_neg] at hle
private lemma summable_pair_site_of_nat (f : ℕ → ℝ) (hf : Summable fun n : ℕ ↦ f (n + 1)) (i : ℤ) :
    Summable fun j : {j : ℤ // j ≠ i} ↦ f (i - j.1).natAbs := by
  let g : ℕ ⊕ ℕ → {j : ℤ // j ≠ i} :=
    Sum.elim (fun n ↦ ⟨i + (n + 1 : ℕ), by omega⟩) (fun n ↦ ⟨i - (n + 1 : ℕ), by omega⟩)
  have hbi : Function.Bijective g := ⟨fun s₁ s₂ h ↦ by
      have hv := congrArg Subtype.val h
      cases s₁ <;> cases s₂ <;> dsimp only [g, Sum.elim_inl, Sum.elim_inr] at hv
      · congr 1; omega
      · omega
      · omega
      · congr 1; omega,
    fun j ↦ by
      have hne := j.2; by_cases hlt : i < j.1
      · exact ⟨Sum.inl (j.1 - i - 1).toNat, Subtype.ext (by dsimp [g]; omega)⟩
      · exact ⟨Sum.inr (i - j.1 - 1).toNat, Subtype.ext (by dsimp [g]; omega)⟩⟩
  rw [← (Equiv.ofBijective g hbi).summable_iff]
  refine (summable_sum_elim hf hf).congr fun s ↦ ?_
  cases s with
  | inl n => change f (n + 1) = f (i - (i + ((n + 1 : ℕ) : ℤ))).natAbs; congr 1; omega
  | inr n => change f (n + 1) = f (i - (i - ((n + 1 : ℕ) : ℤ))).natAbs; congr 1; omega
private lemma summable_pair_mem_iff (i : ℤ) (g : Finset ℤ → ℝ)
    (hg0 : ∀ Λ : Finset ℤ, Λ.card ≠ 2 → g Λ = 0) :
    (Summable fun Λ : {Λ : Finset ℤ // i ∈ Λ} ↦ g Λ.1) ↔
      Summable fun j : {j : ℤ // j ≠ i} ↦ g {i, j.1} := by
  let emb : {j : ℤ // j ≠ i} → {Λ : Finset ℤ // i ∈ Λ} := fun j ↦ ⟨{i, j.1}, by simp⟩
  have hinj : Function.Injective emb := fun j₁ j₂ h ↦ Subtype.ext <| by
    have hset : ({i, j₁.1} : Finset ℤ) = {i, j₂.1} := congrArg Subtype.val h
    have hmem : j₁.1 ∈ ({i, j₂.1} : Finset ℤ) := hset ▸ by simp
    exact (by simpa using hmem : j₁.1 = i ∨ j₁.1 = j₂.1).resolve_left j₁.2
  refine (hinj.summable_iff fun Λ hΛ ↦ ?_).symm
  by_contra hne
  have hc : Λ.1.card = 2 := by by_contra h; exact hne (hg0 Λ.1 h)
  obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp hc
  rcases (by simpa [hEq] using Λ.2 : i = a ∨ i = b) with rfl | rfl
  · exact hΛ ⟨⟨b, hab.symm⟩, Subtype.ext hEq.symm⟩
  · exact hΛ ⟨⟨a, hab⟩, Subtype.ext (by rw [hEq, Finset.pair_comm])⟩
/-- `isingPotential β J` is a summable interaction potential whenever `∑ |J (n + 1)| < ∞`. -/
theorem isingPotential_isSummablePotential (β : ℝ) (J : ℕ → ℝ)
    (hJ : Summable fun n : ℕ ↦ |J (n + 1)|) : (isingPotential β J).IsSummablePotential := by
  rw [InteractionPotential.isSummablePotential_iff]; intro i
  rw [summable_pair_mem_iff i _ fun _ h ↦ isingPotential_potNorm_of_card_ne_two β J h]
  exact ((summable_pair_site_of_nat (fun n ↦ |J n|) hJ i).mul_left |β / 2|).congr fun j ↦ by
    rw [isingPotential_potNorm_pair β J j.2.symm, abs_mul]
/-- Power-law coupling $J(n) = n^{-\alpha}$ for $n \ge 1$ and $J(0) = 0$. -/
noncomputable def powerLawJ (α : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else (n : ℝ) ^ (-α)
/-- Definitional unfolding of `powerLawJ`. -/
theorem powerLawJ_def (α : ℝ) (n : ℕ) :
    powerLawJ α n = if n = 0 then 0 else (n : ℝ) ^ (-α) := by rfl
/-- `powerLawJ α 0 = 0`. -/
@[simp] theorem powerLawJ_zero (α : ℝ) : powerLawJ α 0 = 0 := by rw [powerLawJ_def]; simp
/-- `powerLawJ α (n + 1) = (n + 1)^{-α}`. -/
@[simp] theorem powerLawJ_succ (α : ℝ) (n : ℕ) :
    powerLawJ α (n + 1) = ((n + 1 : ℕ) : ℝ) ^ (-α) := by rw [powerLawJ_def]; simp
/-- Nonnegativity of `powerLawJ`. -/
theorem powerLawJ_nonneg (α : ℝ) (n : ℕ) : 0 ≤ powerLawJ α n := by
  rw [powerLawJ_def]; split_ifs <;> positivity
/-- Summability of `powerLawJ α (n + 1)` for `1 < α`. -/
theorem powerLawJ_summable {α : ℝ} (hα : 1 < α) :
    Summable fun n : ℕ ↦ |powerLawJ α (n + 1)| :=
  ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow (p := -α) |>.mpr (by linarith))).congr fun _ ↦ by
    rw [powerLawJ_succ, abs_of_nonneg (by positivity)]
end IsingPotential

/-! ### Symmetric expanding volumes and the Ising specification sequence -/
section IsingSpecSeq
/-- Symmetric expanding volumes $\Lambda_{2k} = [-k, k]$ and $\Lambda_{2k+1} = [-k, k+1]$. -/
def isingΛ (n : ℕ) : Finset ℤ :=
  Finset.Icc (-((n / 2 : ℕ) : ℤ)) (((n / 2 + n % 2 : ℕ) : ℤ))
/-- Definitional unfolding of `isingΛ`. -/
theorem isingΛ_def (n : ℕ) :
    isingΛ n = Finset.Icc (-((n / 2 : ℕ) : ℤ)) (((n / 2 + n % 2 : ℕ) : ℤ)) := by rfl
/-- Even volume formula `isingΛ (2 * k) = Finset.Icc (-k) k`. -/
theorem isingΛ_even (k : ℕ) : isingΛ (2 * k) = Finset.Icc (-(k : ℤ)) (k : ℤ) := by
  rw [isingΛ_def]; congr 1 <;> [congr 1; skip] <;> exact_mod_cast (by omega)
/-- Odd volume formula `isingΛ (2 * k + 1) = Finset.Icc (-k) (k + 1)`. -/
theorem isingΛ_odd (k : ℕ) :
    isingΛ (2 * k + 1) = Finset.Icc (-(k : ℤ)) ((k + 1 : ℕ) : ℤ) := by
  rw [isingΛ_def]; congr 1 <;> [congr 1; skip] <;> exact_mod_cast (by omega)
/-- Enumeration of sites $i_n \in \Lambda_n \setminus \Lambda_{n-1}$:
$i_0 = 0$, $i_{2k+1} = k + 1$, $i_{2k+2} = -(k + 1)$. -/
def isingSite (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n % 2 = 1 then ((n / 2 + 1 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ)
/-- Definitional unfolding of `isingSite`. -/
theorem isingSite_def (n : ℕ) : isingSite n =
    if n = 0 then 0 else if n % 2 = 1 then ((n / 2 + 1 : ℕ) : ℤ) else -((n / 2 : ℕ) : ℤ) := by
  rfl
/-- `isingSite 0 = 0`. -/
@[simp] theorem isingSite_zero : isingSite 0 = 0 := by rfl
/-- `isingSite (2 * k + 1) = k + 1`. -/
theorem isingSite_odd (k : ℕ) : isingSite (2 * k + 1) = ((k + 1 : ℕ) : ℤ) := by
  rw [isingSite_def, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  exact_mod_cast (by omega : (2 * k + 1) / 2 + 1 = k + 1)
/-- `isingSite (2 * k + 2) = -(k + 1)`. -/
theorem isingSite_even_succ (k : ℕ) : isingSite (2 * k + 2) = -((k + 1 : ℕ) : ℤ) := by
  rw [isingSite_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  congr 1; exact_mod_cast (by omega : (2 * k + 2) / 2 = k + 1)
private def isingSiteInv (z : ℤ) : ℕ :=
  if z = 0 then 0 else if 0 < z then 2 * z.toNat - 1 else 2 * (-z).toNat
private lemma isingSiteInv_isingSite (n : ℕ) : isingSiteInv (isingSite n) = n := by
  rcases n with _ | n
  · simp [isingSiteInv]
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 1 = 2 * k + 1 by omega, isingSite_odd, isingSiteInv]; split_ifs <;> omega
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, isingSite_even_succ, isingSiteInv]
      split_ifs <;> omega
private lemma isingSite_isingSiteInv (z : ℤ) : isingSite (isingSiteInv z) = z := by
  rw [isingSiteInv]; split_ifs with h0 hpos
  · simp [h0]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = ((k + 1 : ℕ) : ℤ) := ⟨z.toNat - 1, by omega⟩
    rw [show 2 * ((k + 1 : ℕ) : ℤ).toNat - 1 = 2 * k + 1 by omega, isingSite_odd]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = -((k + 1 : ℕ) : ℤ) := ⟨(-z).toNat - 1, by omega⟩
    rw [show 2 * (- -((k + 1 : ℕ) : ℤ)).toNat = 2 * k + 2 by omega, isingSite_even_succ]
/-- `isingSite : ℕ → ℤ` is a bijection. -/
theorem isingSite_bijective : Function.Bijective isingSite :=
  Function.bijective_iff_has_inverse.mpr
    ⟨isingSiteInv, isingSiteInv_isingSite, isingSite_isingSiteInv⟩
/-- `isingSite (n + 1)` is not in `isingΛ n`. -/
theorem isingSite_succ_notMem_isingΛ (n : ℕ) : isingSite (n + 1) ∉ isingΛ n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, isingΛ_even, isingSite_odd, Finset.mem_Icc]; omega
  · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, isingΛ_odd, isingSite_even_succ, Finset.mem_Icc]
    omega
/-- Single-site step `isingΛ (n + 1) = insert (isingSite (n + 1)) (isingΛ n)`. -/
theorem isingΛ_succ (n : ℕ) : isingΛ (n + 1) = insert (isingSite (n + 1)) (isingΛ n) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, isingΛ_odd, isingΛ_even, isingSite_odd]
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, isingΛ_even, isingΛ_odd,
      show 2 * (k + 1) = 2 * k + 2 by omega, isingSite_even_succ]
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
/-- Volume representation `isingΛ n = (Finset.range (n + 1)).image isingSite`. -/
theorem isingΛ_eq_image_range (n : ℕ) : isingΛ n = (Finset.range (n + 1)).image isingSite := by
  induction n with
  | zero => ext k; simp [isingΛ_def, isingSite_zero]
  | succ n ih =>
    rw [isingΛ_succ, ih]; conv_rhs => rw [Finset.range_add_one, Finset.image_insert]
/-- Site membership characterization `isingSite m ∈ isingΛ n ↔ m ≤ n`. -/
theorem isingSite_mem_isingΛ_iff (m n : ℕ) : isingSite m ∈ isingΛ n ↔ m ≤ n := by
  rw [isingΛ_eq_image_range, Finset.mem_image]
  exact ⟨fun ⟨a, ha, heq⟩ ↦ isingSite_bijective.1 heq ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp ha),
    fun hmn ↦ ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hmn), rfl⟩⟩
private lemma summable_ising_terms {α : ℝ} (hα : 1 < α) (n : ℕ) :
    Summable fun j : ℕ ↦ ((|isingSite n - isingSite (n + j + 1)| : ℤ) : ℝ) ^ (-α) := by
  have hsub : Summable fun d : {d : ℤ // d ≠ 0} ↦ |powerLawJ α d.1.natAbs| :=
    (summable_pair_site_of_nat (fun k ↦ |powerLawJ α k|) (powerLawJ_summable hα) 0).congr
      fun _ ↦ by simp
  have hinj : Function.Injective fun j : ℕ ↦ (⟨isingSite n - isingSite (n + j + 1),
      sub_ne_zero.mpr (isingSite_bijective.1.ne (by omega))⟩ : {d : ℤ // d ≠ 0}) :=
    fun j₁ j₂ h ↦ by
      have h1 : isingSite (n + j₁ + 1) = isingSite (n + j₂ + 1) := by
        have := congrArg Subtype.val h; dsimp only at this; omega
      have := isingSite_bijective.1 h1; omega
  refine (hsub.comp_injective hinj).congr fun j ↦ ?_
  have hnat : (isingSite n - isingSite (n + j + 1)).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (isingSite_bijective.1.ne (by omega)))
  change |powerLawJ α (isingSite n - isingSite (n + j + 1)).natAbs| = _
  rw [powerLawJ_def, ite_eq_right_iff.mpr (fun h ↦ (hnat h).elim), abs_of_nonneg (by positivity)]
  congr 1; rw [← Int.cast_natCast, Int.natCast_natAbs]
private noncomputable def isingExp (β α : ℝ) (n : ℕ) (x : ℤ → Bool) : ℝ :=
  (β / 2) * ∑' j : ℕ, ((|isingSite n - isingSite (n + j + 1)| : ℤ) : ℝ) ^ (-α) *
    spinVal (x (isingSite n)) * spinVal (x (isingSite (n + j + 1)))
private lemma norm_isingExp_term_eq (α : ℝ) (n j : ℕ) (x : ℤ → Bool) :
    ‖((|isingSite n - isingSite (n + j + 1)| : ℤ) : ℝ) ^ (-α) *
      spinVal (x (isingSite n)) * spinVal (x (isingSite (n + j + 1)))‖ =
      ((|isingSite n - isingSite (n + j + 1)| : ℤ) : ℝ) ^ (-α) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_spinVal, abs_spinVal, mul_one, mul_one,
    abs_of_nonneg (by positivity)]
private lemma summable_isingExp_term {α : ℝ} (hα : 1 < α) (n : ℕ) (x : ℤ → Bool) :
    Summable fun j : ℕ ↦ ((|isingSite n - isingSite (n + j + 1)| : ℤ) : ℝ) ^ (-α) *
      spinVal (x (isingSite n)) * spinVal (x (isingSite (n + j + 1))) :=
  (summable_ising_terms hα n).of_norm_bounded fun j ↦ (norm_isingExp_term_eq α n j x).le
private lemma abs_isingExp_le {α : ℝ} (hα : 1 < α) (β : ℝ) (n : ℕ) (x : ℤ → Bool) :
    |isingExp β α n x| ≤
      |β / 2| * ∑' j : ℕ, ((|isingSite n - isingSite (n + j + 1)| : ℤ) : ℝ) ^ (-α) := by
  rw [isingExp, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hnorm := (summable_ising_terms hα n).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun j ↦ (norm_isingExp_term_eq α n j x).le
  exact (Real.norm_eq_abs _).symm.trans_le ((norm_tsum_le_tsum_norm hnorm).trans
    (hnorm.tsum_le_tsum (fun j ↦ (norm_isingExp_term_eq α n j x).le) (summable_ising_terms hα n)))
private lemma measurable_tsum_nat {α : Type*} (m : MeasurableSpace α) {f : ℕ → α → ℝ}
    (hf : ∀ j, Measurable[m] (f j)) : Measurable[m] (fun x ↦ ∑' j, f j x) :=
  let _ : MeasurableSpace α := m; Measurable.tsum hf
/-- Specification sequence `{\Lambda_n, f_n}` for the 1D power-law Ising model. -/
noncomputable def isingSpecSeq (β α : ℝ) (_hβ : 0 < β) (hα : 1 < α) : SpecSeq ℤ Bool where
  Λ := isingΛ
  f n x := Real.exp (isingExp β α n x)
  exists_singleton_zero := ⟨0, fun _ ↦ by simp [isingΛ_def]⟩
  exists_insert_succ n := ⟨isingSite (n + 1), isingSite_succ_notMem_isingΛ n,
    fun _ ↦ by rw [isingΛ_succ, Finset.mem_insert]⟩
  pos _ _ := Real.exp_pos _
  bdd n :=
    ⟨Real.exp (|β / 2| * ∑' j : ℕ, ((|isingSite n - isingSite (n + j + 1)| : ℤ) : ℝ) ^ (-α)),
     fun x ↦ by
       rw [abs_of_pos (Real.exp_pos _)]
       exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_isingExp_le hα β n x))⟩
  measurable_zero :=
    (measurable_const.mul (Measurable.tsum fun _ ↦
      (measurable_const.mul ((measurable_of_countable spinVal).comp (measurable_pi_apply _))).mul
        ((measurable_of_countable spinVal).comp (measurable_pi_apply _)))).exp
  measurable_succ n := by
    let m := cylinderEvents (X := fun _ : ℤ ↦ Bool) ((isingΛ n : Set ℤ)ᶜ)
    have hms : ∀ r : ℕ, n < r → Measurable[m] (fun x : ℤ → Bool ↦ spinVal (x (isingSite r))) :=
      fun r hr ↦ (measurable_of_countable spinVal).comp
        (measurable_cylinderEvent_apply (X := fun _ : ℤ ↦ Bool)
          (by rw [Set.mem_compl_iff, Finset.mem_coe, isingSite_mem_isingΛ_iff]; omega))
    exact (measurable_const.mul (measurable_tsum_nat m fun j ↦
      (measurable_const.mul (hms (n + 1) (by omega))).mul (hms (n + 1 + j + 1) (by omega)))).exp
/-- Volume evaluation of `isingSpecSeq`. -/
@[simp] theorem isingSpecSeq_Λ (β α : ℝ) (hβ : 0 < β) (hα : 1 < α) (n : ℕ) :
    (isingSpecSeq β α hβ hα).Λ n = isingΛ n := by rfl
/-- Weight evaluation of `isingSpecSeq`. -/
@[simp] theorem isingSpecSeq_f_apply (β α : ℝ) (hβ : 0 < β) (hα : 1 < α) (n : ℕ) (x : ℤ → Bool) :
    (isingSpecSeq β α hβ hα).f n x =
      Real.exp ((β / 2) * ∑' j : ℕ, ((|isingSite n - isingSite (n + j + 1)| : ℤ) : ℝ) ^ (-α) *
        spinVal (x (isingSite n)) * spinVal (x (isingSite (n + j + 1)))) := by rfl
/-- Continuity of `isingSpecSeq`. -/
theorem isingSpecSeq_isContinuous (β α : ℝ) (hβ : 0 < β) (hα : 1 < α) :
    (isingSpecSeq β α hβ hα).IsContinuous := by
  rw [SpecSeq.isContinuous_iff]; intro n
  exact (continuous_const.mul (continuous_tsum (fun _ ↦ (continuous_const.mul
      ((continuous_of_discreteTopology (f := spinVal)).comp (continuous_apply _))).mul
      ((continuous_of_discreteTopology (f := spinVal)).comp (continuous_apply _)))
    (summable_ising_terms hα n) fun j x ↦ (norm_isingExp_term_eq α n j x).le)).rexp
/-- `isingSpecSeq β α hβ hα` represents the Gibbs specification of
`isingPotential β (powerLawJ α)`. -/
theorem isingSpecSeq_isFor (β α : ℝ) (hβ : 0 < β) (hα : 1 < α) :
    (isingSpecSeq β α hβ hα).IsFor
      (Specification.ofPotential (isingPotential β (powerLawJ α))
        (isingPotential_isSummablePotential β (powerLawJ α) (powerLawJ_summable hα))) := by
  have hsum := isingPotential_isSummablePotential β (powerLawJ α) (powerLawJ_summable hα)
  rw [SpecSeq.isFor_iff]; intro n x
  have hprod : ∀ y : ℤ → Bool,
      (∏ m ∈ Finset.range (n + 1), (isingSpecSeq β α hβ hα).f m y) =
        Real.exp (-(isingPotential β (powerLawJ α)).hamiltonian (isingΛ n) y) := fun y ↦ by
    rw [Finset.prod_congr rfl fun m _ ↦ isingSpecSeq_f_apply β α hβ hα m y, ← Real.exp_sum]
    congr 1; rw [InteractionPotential.hamiltonian_def, ← tsum_neg]
    let A := {K : Finset ℤ // K.Nonempty ∧ ¬ Disjoint K (isingΛ n)}
    let emb : Fin (n + 1) × ℕ → A := fun p ↦
      ⟨{isingSite p.1.1, isingSite (p.1.1 + p.2 + 1)}, Finset.insert_nonempty _ _,
        Finset.not_disjoint_iff.mpr
          ⟨isingSite p.1.1, by simp, (isingSite_mem_isingΛ_iff p.1.1 n).mpr (by omega)⟩⟩
    have hinj : Function.Injective emb := by
      rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ h
      have hset : ({isingSite m₁.1, isingSite (m₁.1 + j₁ + 1)} : Finset ℤ) =
          {isingSite m₂.1, isingSite (m₂.1 + j₂ + 1)} := congrArg Subtype.val h
      have hmem : ∀ {a b c : ℕ},
          isingSite a ∈ ({isingSite b, isingSite c} : Finset ℤ) → a = b ∨ a = c :=
        fun {a b c} hm ↦ (by simpa using hm : isingSite a = isingSite b ∨
          isingSite a = isingSite c).imp (fun h ↦ isingSite_bijective.1 h)
            (fun h ↦ isingSite_bijective.1 h)
      have h1 : m₁.1 = m₂.1 ∨ m₁.1 = m₂.1 + j₂ + 1 :=
        hmem (hset ▸ (by simp : isingSite m₁.1 ∈ ({isingSite m₁.1, _} : Finset ℤ)))
      have h2 : m₂.1 = m₁.1 ∨ m₂.1 = m₁.1 + j₁ + 1 :=
        hmem (hset.symm ▸ (by simp : isingSite m₂.1 ∈ ({isingSite m₂.1, _} : Finset ℤ)))
      have h3 : m₁.1 + j₁ + 1 = m₂.1 ∨ m₁.1 + j₁ + 1 = m₂.1 + j₂ + 1 :=
        hmem (hset ▸ (by simp :
          isingSite (m₁.1 + j₁ + 1) ∈ ({isingSite m₁.1, isingSite (m₁.1 + j₁ + 1)} : Finset ℤ)))
      exact Prod.ext (Fin.ext (by omega : m₁.1 = m₂.1)) (by omega : j₁ = j₂)
    have hsupp : Function.support (fun K : A ↦ -(isingPotential β (powerLawJ α)).val K.1 y) ⊆
        Set.range emb := fun K hK ↦ by
      have hc : K.1.card = 2 := by
        by_contra h; exact hK (by simp [isingPotential_val_of_card_ne_two β (powerLawJ α) h y])
      obtain ⟨a, b, hab, hKeq⟩ := Finset.card_eq_two.mp hc
      set u := isingSiteInv a; set v := isingSiteInv b
      have huv : u ≠ v := fun h ↦
        hab (by simpa [u, v, isingSite_isingSiteInv] using congrArg isingSite h)
      have hmle : min u v ≤ n := by
        obtain ⟨c, hcK, hcΛ⟩ := Finset.not_disjoint_iff.mp K.2.2
        have hcle := (isingSite_mem_isingΛ_iff _ n).mp (by rwa [isingSite_isingSiteInv])
        rcases (by simpa [hKeq] using hcK : c = a ∨ c = b) with rfl | rfl <;> omega
      refine ⟨(⟨min u v, Nat.lt_succ_of_le hmle⟩, max u v - min u v - 1), Subtype.ext ?_⟩
      change ({isingSite (min u v),
        isingSite (min u v + (max u v - min u v - 1) + 1)} : Finset ℤ) = K.1
      rw [show min u v + (max u v - min u v - 1) + 1 = max u v by omega, hKeq]
      rcases le_total u v with h | h
      · rw [min_eq_left h, max_eq_right h, isingSite_isingSiteInv, isingSite_isingSiteInv]
      · rw [min_eq_right h, max_eq_left h, isingSite_isingSiteInv, isingSite_isingSiteInv,
          Finset.pair_comm]
    rw [← hinj.tsum_eq hsupp]
    have hsumm : Summable fun p : Fin (n + 1) × ℕ ↦
        -(isingPotential β (powerLawJ α)).val (emb p).1 y :=
      ((isingPotential β (powerLawJ α)).summable_val_not_disjoint hsum
        (isingΛ n) y).neg.comp_injective hinj
    rw [hsumm.tsum_prod' (fun _ ↦ hsumm.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2), tsum_fintype,
      show (∑ b : Fin (n + 1), ∑' c : ℕ, -(isingPotential β (powerLawJ α)).val (emb (b, c)).1 y) =
        ∑ m ∈ Finset.range (n + 1), ∑' j : ℕ,
          -(isingPotential β (powerLawJ α)).val {isingSite m, isingSite (m + j + 1)} y from
        Fin.sum_univ_eq_sum_range (fun m ↦ ∑' j : ℕ,
          -(isingPotential β (powerLawJ α)).val {isingSite m, isingSite (m + j + 1)} y) (n + 1)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
    have hne : isingSite m ≠ isingSite (m + j + 1) := isingSite_bijective.1.ne (by omega)
    rw [isingPotential_val_pair β (powerLawJ α) hne y, powerLawJ_def,
      ite_eq_right_iff.mpr (fun h ↦ (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne) h).elim),
      ← Int.cast_natCast, Int.natCast_natAbs]; ring
  simp only [isingSpecSeq_Λ, Specification.ofPotential_phi, hprod]
end IsingSpecSeq

/-! ### Exact lower and upper ratio variation formulas -/
section RatioFormulas
private noncomputable def tailPSeries (α : ℝ) (m : ℕ) : ℝ := ∑' j : ℕ, ((m + j : ℕ) : ℝ) ^ (-α)
private lemma summable_tailPSeries {α : ℝ} (hα : 1 < α) (m : ℕ) :
    Summable fun j : ℕ ↦ ((m + j : ℕ) : ℝ) ^ (-α) :=
  ((summable_nat_add_iff m).mpr
    (Real.summable_nat_rpow (p := -α) |>.mpr (by linarith))).congr fun _ ↦ by simp [add_comm]
private lemma tailPSeries_nonneg (α : ℝ) (m : ℕ) : 0 ≤ tailPSeries α m :=
  tsum_nonneg fun _ ↦ by positivity
private lemma tailPSeries_succ {α : ℝ} (hα : 1 < α) (m : ℕ) :
    tailPSeries α m = (m : ℝ) ^ (-α) + tailPSeries α (m + 1) := by
  rw [tailPSeries, (summable_tailPSeries hα m).tsum_eq_zero_add]
  simp only [add_zero, tailPSeries]; congr 1; exact tsum_congr fun _ ↦ by congr 2; omega
private lemma tailPSeries_antitone {α : ℝ} (hα : 1 < α) {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁)
    (hle : m₁ ≤ m₂) : tailPSeries α m₂ ≤ tailPSeries α m₁ :=
  (summable_tailPSeries hα m₂).tsum_le_tsum (fun j ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hle j) (by linarith)) (summable_tailPSeries hα m₁)
private lemma isingSpecSeq_ratioInf_eq {β α : ℝ} (hβ : 0 < β) (hα : 1 < α) (i : ℕ) {Δ : Set ℤ}
    (hi : isingSite i ∈ Δ) :
    ratioInf Δ ((isingSpecSeq β α hβ hα).f i) =
      Real.exp (-β * ∑' j : {j : ℕ // isingSite (i + j + 1) ∉ Δ},
        ((|isingSite i - isingSite (i + j.1 + 1)| : ℤ) : ℝ) ^ (-α)) := by
  classical
  let seq := isingSpecSeq β α hβ hα
  let c (j : ℕ) : ℝ := ((|isingSite i - isingSite (i + j + 1)| : ℤ) : ℝ) ^ (-α)
  have hS_eq : (∑' j : {j : ℕ // isingSite (i + j + 1) ∉ Δ}, c j.1) =
      ∑' j : ℕ, if isingSite (i + j + 1) ∈ Δ then (0 : ℝ) else c j := by
    rw [← tsum_subtype_eq_of_support_subset (s := {j | isingSite (i + j + 1) ∉ Δ}) fun j hj ↦ by
      by_contra h; exact hj (by simp [show isingSite (i + j + 1) ∈ Δ by simpa using h])]
    exact tsum_congr fun j ↦ by simp [show isingSite (i + j.1 + 1) ∉ Δ from j.2]
  have hind_sum : Summable fun j : ℕ ↦ if isingSite (i + j + 1) ∈ Δ then (0 : ℝ) else c j :=
    (summable_ising_terms hα i).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      fun _ ↦ by split_ifs <;> [positivity; exact le_rfl]
  have hdiv : ∀ x y : ℤ → Bool, agreeOn Δ x y → seq.f i x / seq.f i y =
      Real.exp ((β / 2) * ∑' j : ℕ, c j * spinVal (x (isingSite i)) *
        (spinVal (x (isingSite (i + j + 1))) - spinVal (y (isingSite (i + j + 1))))) :=
    fun x y hxy ↦ by
      rw [isingSpecSeq_f_apply, isingSpecSeq_f_apply, ← Real.exp_sub, ← mul_sub,
        ← (summable_isingExp_term hα i x).tsum_sub (summable_isingExp_term hα i y)]
      congr 2; refine tsum_congr fun _ ↦ ?_; rw [agreeOn_iff.mp hxy (isingSite i) hi]; ring
  rw [hS_eq]; refine le_antisymm ?_ ?_
  · let x₀ : ℤ → Bool := fun z ↦ decide (z ∈ Δ); let y₀ : ℤ → Bool := fun _ ↦ true
    have hag : agreeOn Δ x₀ y₀ := agreeOn_iff.mpr fun k hk ↦ by simp [x₀, y₀, hk]
    refine (ratioInf_le_div (fun x ↦ (seq.pos i x).le) hag).trans_eq ?_
    rw [hdiv x₀ y₀ hag, ← tsum_mul_left, ← tsum_mul_left]; congr 1; refine tsum_congr fun j ↦ ?_
    rw [show spinVal (x₀ (isingSite i)) = 1 by simp [x₀, hi], mul_one]
    by_cases hmem : isingSite (i + j + 1) ∈ Δ <;> simp [x₀, y₀, hmem]; ring
  · refine le_ratioInf fun x y hxy ↦ ?_
    rw [hdiv x y hxy]; refine Real.exp_le_exp.mpr ?_; rw [← tsum_mul_left, ← tsum_mul_left]
    refine (hind_sum.mul_left (-β)).tsum_le_tsum (fun j ↦ ?_)
      ((((summable_isingExp_term hα i x).sub (summable_isingExp_term hα i y)).mul_left
        (β / 2)).congr fun _ ↦ by rw [agreeOn_iff.mp hxy (isingSite i) hi]; ring)
    by_cases hmem : isingSite (i + j + 1) ∈ Δ
    · simp [hmem, agreeOn_iff.mp hxy _ hmem]
    · simp only [hmem, ↓reduceIte]
      have hbd : -2 ≤ spinVal (x (isingSite i)) *
          (spinVal (x (isingSite (i + j + 1))) - spinVal (y (isingSite (i + j + 1)))) := by
        cases x (isingSite i) <;> cases x (isingSite (i + j + 1)) <;>
          cases y (isingSite (i + j + 1)) <;> norm_num
      linarith [mul_le_mul_of_nonneg_left hbd
        (mul_nonneg (by linarith : 0 ≤ β / 2) (by positivity : 0 ≤ c j))]
private lemma isingSpecSeq_ratioSup_eq {β α : ℝ} (hβ : 0 < β) (hα : 1 < α) (i : ℕ) {Δ : Set ℤ}
    (hi : isingSite i ∈ Δ) :
    ratioSup Δ ((isingSpecSeq β α hβ hα).f i) =
      Real.exp (β * ∑' j : {j : ℕ // isingSite (i + j + 1) ∉ Δ},
        ((|isingSite i - isingSite (i + j.1 + 1)| : ℤ) : ℝ) ^ (-α)) := by
  rw [ratioSup_eq_inv_ratioInf _ ((isingSpecSeq β α hβ hα).pos i)
      (eratioSup_ne_top_of_continuous _ ((isingSpecSeq β α hβ hα).pos i)
        ((SpecSeq.isContinuous_iff _).mp (isingSpecSeq_isContinuous β α hβ hα) i)),
    isingSpecSeq_ratioInf_eq hβ hα i hi, ← Real.exp_neg, neg_mul, neg_neg]
private lemma isingSite_shift_inv {i k : ℕ} {z : ℤ} (hz : z ∉ isingΛ (i + k)) :
    isingSite (i + (isingSiteInv z - i - 1) + 1) = z := by
  have hgt : i + k < isingSiteInv z := by
    by_contra hle; push Not at hle
    exact hz (by rw [← isingSite_isingSiteInv z]; exact (isingSite_mem_isingΛ_iff _ _).mpr hle)
  rw [show i + (isingSiteInv z - i - 1) + 1 = isingSiteInv z by omega, isingSite_isingSiteInv]
private lemma isingSpecSeq_ratioInf_isingΛ {β α : ℝ} (hβ : 0 < β) (hα : 1 < α) (i k : ℕ) :
    ratioInf (isingΛ (i + k) : Set ℤ) ((isingSpecSeq β α hβ hα).f i) =
      Real.exp (-β *
        (tailPSeries α ((((i + k) / 2 + (i + k) % 2 : ℕ) : ℤ) - isingSite i + 1).toNat +
          tailPSeries α (isingSite i + (((i + k) / 2 : ℕ) : ℤ) + 1).toNat)) := by
  have hi : isingSite i ∈ (isingΛ (i + k) : Set ℤ) :=
    Finset.mem_coe.mpr ((isingSite_mem_isingΛ_iff i (i + k)).mpr (Nat.le_add_right i k))
  rw [isingSpecSeq_ratioInf_eq hβ hα i hi]; congr 2
  set L : ℤ := -(((i + k) / 2 : ℕ) : ℤ); set R : ℤ := (((i + k) / 2 + (i + k) % 2 : ℕ) : ℤ)
  have hi_mem : L ≤ isingSite i ∧ isingSite i ≤ R :=
    Finset.mem_Icc.mp ((isingSite_mem_isingΛ_iff i (i + k)).mpr (Nat.le_add_right i k))
  let a : ℕ := (R - isingSite i + 1).toNat; let b : ℕ := (isingSite i - L + 1).toNat
  rw [show (isingSite i + (((i + k) / 2 : ℕ) : ℤ) + 1).toNat = b by omega]
  have hR_out : ∀ m : ℕ, R + 1 + (m : ℤ) ∉ isingΛ (i + k) := fun _ ↦ by
    rw [isingΛ_def, Finset.mem_Icc]; omega
  have hL_out : ∀ m : ℕ, L - 1 - (m : ℤ) ∉ isingΛ (i + k) := fun _ ↦ by
    rw [isingΛ_def, Finset.mem_Icc]; omega
  let f : ℕ ⊕ ℕ → {j : ℕ // isingSite (i + j + 1) ∉ (isingΛ (i + k) : Set ℤ)} := Sum.elim
    (fun m ↦ ⟨isingSiteInv (R + 1 + (m : ℤ)) - i - 1, by
      show isingSite (i + (_ - i - 1) + 1) ∉ (isingΛ (i + k) : Set ℤ)
      rw [isingSite_shift_inv (hR_out m)]; exact Finset.mem_coe.not.mpr (hR_out m)⟩)
    (fun m ↦ ⟨isingSiteInv (L - 1 - (m : ℤ)) - i - 1, by
      show isingSite (i + (_ - i - 1) + 1) ∉ (isingΛ (i + k) : Set ℤ)
      rw [isingSite_shift_inv (hL_out m)]; exact Finset.mem_coe.not.mpr (hL_out m)⟩)
  have hbi : Function.Bijective f := ⟨fun s₁ s₂ h ↦ by
      have hv := congrArg (fun j : {j : ℕ // _} ↦ isingSite (i + j.1 + 1)) h
      cases s₁ <;> cases s₂ <;> dsimp only [f, Sum.elim_inl, Sum.elim_inr] at hv <;>
        simp only [isingSite_shift_inv (hR_out _), isingSite_shift_inv (hL_out _)] at hv
      · congr 1; omega
      · omega
      · omega
      · congr 1; omega,
    fun j ↦ by
      have hnot : ¬ (L ≤ isingSite (i + j.1 + 1) ∧ isingSite (i + j.1 + 1) ≤ R) := by
        simpa [L, R, isingΛ_def] using Finset.mem_coe.not.mp j.2
      by_cases hR : R < isingSite (i + j.1 + 1)
      · refine ⟨Sum.inl (isingSite (i + j.1 + 1) - (R + 1)).toNat, Subtype.ext ?_⟩
        dsimp only [f, Sum.elim_inl]
        rw [show R + 1 + ((isingSite (i + j.1 + 1) - (R + 1)).toNat : ℤ) =
          isingSite (i + j.1 + 1) by omega, isingSiteInv_isingSite]; omega
      · refine ⟨Sum.inr (L - 1 - isingSite (i + j.1 + 1)).toNat, Subtype.ext ?_⟩
        dsimp only [f, Sum.elim_inr]
        rw [show L - 1 - ((L - 1 - isingSite (i + j.1 + 1)).toNat : ℤ) =
          isingSite (i + j.1 + 1) by omega, isingSiteInv_isingSite]; omega⟩
  rw [← (Equiv.ofBijective f hbi).tsum_eq]
  rw [tsum_congr (g := Sum.elim (fun m : ℕ ↦ ((a + m : ℕ) : ℝ) ^ (-α))
      (fun m : ℕ ↦ ((b + m : ℕ) : ℝ) ^ (-α))) fun s ↦ by
    simp only [Equiv.ofBijective_apply]
    cases s with
    | inl m =>
      dsimp only [f, Sum.elim_inl]; rw [isingSite_shift_inv (hR_out m)]; congr 1
      rw [abs_of_nonpos (by omega)]
      exact_mod_cast (by omega : -(isingSite i - (R + 1 + m)) = a + m)
    | inr m =>
      dsimp only [f, Sum.elim_inr]; rw [isingSite_shift_inv (hL_out m)]; congr 1
      rw [abs_of_nonneg (by omega)]
      exact_mod_cast (by omega : isingSite i - (L - 1 - m) = b + m),
    tsum_sum_elim (summable_tailPSeries hα a) (summable_tailPSeries hα b)]; rfl

/-- Exact even lower ratio variation
$\bar r_{\Lambda_{2k}}(f_0) = \exp(-2\beta \sum_{j=k+1}^\infty j^{-\alpha})$. -/
theorem ising_ratioInf_even {β α : ℝ} (hβ : 0 < β) (hα : 1 < α) (k : ℕ) :
    ratioInf (isingΛ (2 * k) : Set ℤ) ((isingSpecSeq β α hβ hα).f 0) =
      Real.exp (-2 * β * ∑' j : ℕ, ((k + 1 + j : ℕ) : ℝ) ^ (-α)) := by
  have h := isingSpecSeq_ratioInf_isingΛ hβ hα 0 (2 * k)
  simp only [zero_add, isingSite_zero, sub_zero] at h
  rw [h, show ((((2 * k) / 2 + (2 * k) % 2 : ℕ) : ℤ) + 1).toNat = k + 1 by omega,
    show ((((2 * k) / 2 : ℕ) : ℤ) + 1).toNat = k + 1 by omega]; congr 1; rw [tailPSeries]; ring
/-- Exact odd lower ratio variation
$\bar r_{\Lambda_{2k+1}}(f_0) =
\exp(-2\beta \sum_{j=k+1}^\infty j^{-\alpha} + \beta(k+1)^{-\alpha})$. -/
theorem ising_ratioInf_odd {β α : ℝ} (hβ : 0 < β) (hα : 1 < α) (k : ℕ) :
    ratioInf (isingΛ (2 * k + 1) : Set ℤ) ((isingSpecSeq β α hβ hα).f 0) =
      Real.exp (-2 * β * ∑' j : ℕ, ((k + 1 + j : ℕ) : ℝ) ^ (-α) +
        β * ((k + 1 : ℕ) : ℝ) ^ (-α)) := by
  have h := isingSpecSeq_ratioInf_isingΛ hβ hα 0 (2 * k + 1)
  simp only [zero_add, isingSite_zero, sub_zero] at h
  rw [h, show ((((2 * k + 1) / 2 + (2 * k + 1) % 2 : ℕ) : ℤ) + 1).toNat = k + 2 by omega,
    show ((((2 * k + 1) / 2 : ℕ) : ℤ) + 1).toNat = k + 1 by omega]
  have hstep := tailPSeries_succ hα (k + 1); congr 1
  rw [show tailPSeries α (k + 2) = tailPSeries α (k + 1) - ((k + 1 : ℕ) : ℝ) ^ (-α) by linarith,
    tailPSeries]; ring
/-- The infimum of $\bar r_{\Lambda_{i+k}}(f_i)$ over $i \ge 0$ is attained at $i = 0$. -/
theorem ising_ratioInf_le_at {β α : ℝ} (hβ : 0 < β) (hα : 1 < α) (i k : ℕ) :
    ratioInf (isingΛ k : Set ℤ) ((isingSpecSeq β α hβ hα).f 0) ≤
      ratioInf (isingΛ (i + k) : Set ℤ) ((isingSpecSeq β α hβ hα).f i) := by
  have h0 := isingSpecSeq_ratioInf_isingΛ hβ hα 0 k
  simp only [zero_add, isingSite_zero, sub_zero] at h0
  rw [h0, isingSpecSeq_ratioInf_isingΛ hβ hα i k]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (by linarith))
  set a0 := ((((k / 2 + k % 2 : ℕ) : ℤ) + 1)).toNat; set b0 := ((((k / 2 : ℕ) : ℤ) + 1)).toNat
  set ai := ((((i + k) / 2 + (i + k) % 2 : ℕ) : ℤ) - isingSite i + 1).toNat
  set bi := (isingSite i + (((i + k) / 2 : ℕ) : ℤ) + 1).toNat
  have ha0 : a0 = k / 2 + k % 2 + 1 := by omega
  have hb0 : b0 = k / 2 + 1 := by omega
  rcases i with _ | m
  · simp only [ai, bi, a0, b0, zero_add, isingSite_zero, sub_zero, le_rfl]
  · rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hs : isingSite (r + r + 1) = ((r + 1 : ℕ) : ℤ) :=
        (show r + r + 1 = 2 * r + 1 by omega) ▸ isingSite_odd r
      rw [add_comm (tailPSeries α ai) (tailPSeries α bi)]
      exact add_le_add (tailPSeries_antitone hα (by omega) (by simp only [bi, ha0, hs]; omega))
        (by rw [show ai = k / 2 + 1 by simp only [ai, hs]; omega, hb0])
    · have hs : isingSite (2 * r + 1 + 1) = -((r + 1 : ℕ) : ℤ) :=
        (show 2 * r + 1 + 1 = 2 * r + 2 by omega) ▸ isingSite_even_succ r
      exact add_le_add (tailPSeries_antitone hα (by omega) (by simp only [ai, ha0, hs]; omega))
        (by rw [show bi = k / 2 + 1 by simp only [bi, hs]; omega, hb0])
/-- Exact infimum identity
$\inf_{i \ge 0} \bar r_{\Lambda_{i+k}}(f_i) = \bar r_{\Lambda_k}(f_0)$. -/
theorem ising_sInf_ratioInf {β α : ℝ} (hβ : 0 < β) (hα : 1 < α) (k : ℕ) :
    sInf (Set.range fun i : ℕ ↦
      ratioInf (isingΛ (i + k) : Set ℤ) ((isingSpecSeq β α hβ hα).f i)) =
      ratioInf (isingΛ k : Set ℤ) ((isingSpecSeq β α hβ hα).f 0) :=
  le_antisymm (csInf_le ⟨0, fun _ ⟨i, hr⟩ ↦ hr ▸ ratioInf_nonneg fun x ↦
      ((isingSpecSeq β α hβ hα).pos i x).le⟩ ⟨0, by simp⟩)
    (le_csInf ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨i, hr⟩ ↦ hr ▸ ising_ratioInf_le_at hβ hα i k)
private lemma ising_ratioSup_ray {β α : ℝ} (hβ : 0 < β) (hα : 1 < α) {Δ : Set ℤ} (h0 : (0 : ℤ) ∈ Δ)
    (n : ℕ) (sgn : ℤ) (hsgn : |sgn| = 1)
    (hΔ : ∀ z : ℤ, z ∉ Δ ↔ ∃ m : ℕ, z = sgn * ((n + 1 + m : ℕ) : ℤ)) :
    ratioSup Δ ((isingSpecSeq β α hβ hα).f 0) =
      Real.exp (β * ∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ) ^ (-α)) := by
  rw [isingSpecSeq_ratioSup_eq hβ hα 0 (by simpa using h0)]; congr 2
  have hsne : sgn ≠ 0 := fun h ↦ by rw [h, abs_zero] at hsgn; norm_num at hsgn
  have hpos : ∀ m : ℕ, 0 < isingSiteInv (sgn * ((n + 1 + m : ℕ) : ℤ)) := fun m ↦
    Nat.pos_of_ne_zero fun h ↦ by
      have := congrArg isingSite h; rw [isingSite_isingSiteInv, isingSite_zero] at this
      exact (mul_eq_zero.mp this).elim hsne (by omega)
  let emb : ℕ → {j : ℕ // isingSite (0 + j + 1) ∉ Δ} := fun m ↦
    ⟨isingSiteInv (sgn * ((n + 1 + m : ℕ) : ℤ)) - 1, by
      rw [zero_add, Nat.sub_add_cancel (hpos m), isingSite_isingSiteInv]; exact (hΔ _).mpr ⟨m, rfl⟩⟩
  have hbi : Function.Bijective emb := ⟨fun m₁ m₂ h ↦ by
      have h1 : isingSiteInv (sgn * ((n + 1 + m₁ : ℕ) : ℤ)) =
          isingSiteInv (sgn * ((n + 1 + m₂ : ℕ) : ℤ)) := by
        have := congrArg Subtype.val h; dsimp only [emb] at this
        have := hpos m₁; have := hpos m₂; omega
      have h2 := congrArg isingSite h1; rw [isingSite_isingSiteInv, isingSite_isingSiteInv] at h2
      have := mul_left_cancel₀ hsne h2; omega,
    fun j ↦ by
      obtain ⟨m, hm⟩ := (hΔ _).mp j.2
      refine ⟨m, Subtype.ext ?_⟩; dsimp only [emb]; rw [← hm, isingSiteInv_isingSite]; omega⟩
  rw [← (Equiv.ofBijective emb hbi).tsum_eq]; refine tsum_congr fun m ↦ ?_; congr 1
  simp only [Equiv.ofBijective_apply, emb, zero_add, isingSite_zero, zero_sub, abs_neg,
    Nat.sub_add_cancel (hpos m), isingSite_isingSiteInv, abs_mul, hsgn, one_mul,
    abs_of_nonneg (Int.natCast_nonneg _), Int.cast_natCast]
/-- Exact left-ray upper ratio variation
$r_{(-\infty, n]}(f_0) = \exp(\beta \sum_{j=n+1}^\infty j^{-\alpha})$. -/
theorem ising_ratioSup_Iic {β α : ℝ} (hβ : 0 < β) (hα : 1 < α) (n : ℕ) :
    ratioSup (Set.Iic (n : ℤ)) ((isingSpecSeq β α hβ hα).f 0) =
      Real.exp (β * ∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ) ^ (-α)) :=
  ising_ratioSup_ray hβ hα (by simp) n 1 (by norm_num) fun z ↦
    ⟨fun h ↦ ⟨(z - n - 1).toNat, by simp only [Set.mem_Iic, not_le] at h; omega⟩,
     fun ⟨m, hm⟩ ↦ by simp only [Set.mem_Iic, not_le]; omega⟩
/-- Exact right-ray upper ratio variation
$r_{[-n, \infty)}(f_0) = \exp(\beta \sum_{j=n+1}^\infty j^{-\alpha})$. -/
theorem ising_ratioSup_Ici {β α : ℝ} (hβ : 0 < β) (hα : 1 < α) (n : ℕ) :
    ratioSup (Set.Ici (-(n : ℤ))) ((isingSpecSeq β α hβ hα).f 0) =
      Real.exp (β * ∑' j : ℕ, ((n + 1 + j : ℕ) : ℝ) ^ (-α)) :=
  ising_ratioSup_ray hβ hα (by simp) n (-1) (by norm_num) fun z ↦
    ⟨fun h ↦ ⟨(-z - n - 1).toNat, by simp only [Set.mem_Ici, not_le] at h; omega⟩,
     fun ⟨m, hm⟩ ↦ by simp only [Set.mem_Ici, not_le]; omega⟩
end RatioFormulas

/-! ### Regime comparisons at $\alpha > 2$ and $\alpha = 2$ -/
section RegimeComparisons
/-- Integer diameter $\mathrm{diam}(\Lambda) = \max \Lambda - \min \Lambda$ of a finite volume
$\Lambda \subset \mathbb{Z}$ (zero if $\Lambda = \emptyset$). -/
def finsetDiam (Λ : Finset ℤ) : ℕ :=
  if h : Λ.Nonempty then (Λ.max' h - Λ.min' h).toNat else 0
/-- Definitional unfolding of `finsetDiam`. -/
theorem finsetDiam_def (Λ : Finset ℤ) :
    finsetDiam Λ = if h : Λ.Nonempty then (Λ.max' h - Λ.min' h).toNat else 0 := by rfl
/-- `finsetDiam ∅ = 0`. -/
@[simp] theorem finsetDiam_empty : finsetDiam ∅ = 0 := by rw [finsetDiam_def]; simp
/-- Diameter of an unordered pair `{i, j}` equals `|i - j|`. -/
theorem finsetDiam_pair (i j : ℤ) : finsetDiam {i, j} = (i - j).natAbs := by
  simp only [finsetDiam_def, Finset.insert_nonempty, ↓reduceDIte, pair_min', pair_max']; omega
private lemma tailPSeries_two_le_inv {m : ℕ} (hm : 1 ≤ m) :
    tailPSeries 2 (m + 1) ≤ (m : ℝ)⁻¹ := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
  calc (∑ j ∈ Finset.range N, ((m + 1 + j : ℕ) : ℝ) ^ (-2 : ℝ))
      ≤ ∑ j ∈ Finset.range N, (((m + j : ℕ) : ℝ)⁻¹ - ((m + j + 1 : ℕ) : ℝ)⁻¹) :=
        Finset.sum_le_sum fun j _ ↦ by
          have hp1 : (0 : ℝ) < ((m + j : ℕ) : ℝ) := by positivity
          have hp2 : (0 : ℝ) < ((m + j + 1 : ℕ) : ℝ) := by positivity
          rw [show (m + 1 + j : ℕ) = m + j + 1 by omega,
            show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
            Real.rpow_natCast, inv_sub_inv hp1.ne' hp2.ne',
            show ((m + j + 1 : ℕ) : ℝ) - ((m + j : ℕ) : ℝ) = 1 by push_cast; ring,
            one_div, inv_le_inv₀ (pow_pos hp2 2) (mul_pos hp1 hp2), sq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (m + j)) hp2.le
    _ = (m : ℝ)⁻¹ - ((m + N : ℕ) : ℝ)⁻¹ := by
        simpa [add_assoc] using Finset.sum_range_sub' (fun k ↦ ((m + k : ℕ) : ℝ)⁻¹) N
    _ ≤ (m : ℝ)⁻¹ := sub_le_self _ (by positivity)
private lemma tailPSeries_le_rpow_of_gt_two {α : ℝ} (hα : 2 < α) {m : ℕ} (hm : 1 ≤ m) :
    tailPSeries α (m + 1) ≤ (m : ℝ) ^ (1 - α) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  calc tailPSeries α (m + 1)
      ≤ (m : ℝ) ^ (2 - α) * tailPSeries 2 (m + 1) := by
        rw [tailPSeries, tailPSeries, ← tsum_mul_left]
        refine (summable_tailPSeries (by linarith) (m + 1)).tsum_le_tsum (fun j ↦ ?_)
          ((summable_tailPSeries (by norm_num : (1 : ℝ) < 2) (m + 1)).mul_left _)
        rw [show -α = (2 - α) + (-2 : ℝ) by ring, Real.rpow_add (by positivity)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hm_pos
          (by exact_mod_cast (by omega : m ≤ m + 1 + j)) (by linarith)) (by positivity)
    _ ≤ (m : ℝ) ^ (2 - α) * (m : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (tailPSeries_two_le_inv hm) (by positivity)
    _ = (m : ℝ) ^ (1 - α) := by rw [← Real.rpow_neg_one, ← Real.rpow_add hm_pos]; congr 1; ring
private lemma isingPotential_rightTailVar_eq (β : ℝ) (J : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (isingPotential β J).rightTailVar (n : ℤ) = ∑' j : ℕ, |β * J (n + j)| := by
  rw [InteractionPotential.rightTailVar_def]
  let A := {Λ : Finset ℤ // (0 : ℤ) ∈ Λ ∧ ∃ k ∈ Λ, (n : ℤ) ≤ k}
  let emb : ℕ → A := fun j ↦
    ⟨{0, ((n + j : ℕ) : ℤ)}, by simp, ⟨((n + j : ℕ) : ℤ), by simp, by omega⟩⟩
  have hinj : Function.Injective emb := fun j₁ j₂ h ↦ by
    have hset : ({0, ((n + j₁ : ℕ) : ℤ)} : Finset ℤ) = {0, ((n + j₂ : ℕ) : ℤ)} :=
      congrArg Subtype.val h
    have hmem : ((n + j₁ : ℕ) : ℤ) ∈ ({0, ((n + j₂ : ℕ) : ℤ)} : Finset ℤ) := hset ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega
  have hsupp : Function.support (fun Λ : A ↦ (isingPotential β J).potVar Λ.1) ⊆ Set.range emb :=
    fun Λ hΛ ↦ by
      have hc : Λ.1.card = 2 := by
        by_contra h; exact hΛ (isingPotential_potVar_of_card_ne_two β J h)
      obtain ⟨k, hk, hkn⟩ := Λ.2.2
      have hΛeq : Λ.1 = {0, k} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset Λ.2.1 (Finset.singleton_subset_iff.mpr hk))
        (by rw [hc, Finset.card_pair (by omega : (0 : ℤ) ≠ k)])).symm
      refine ⟨(k - (n : ℤ)).toNat, Subtype.ext ?_⟩
      change ({0, ((n + (k - (n : ℤ)).toNat : ℕ) : ℤ)} : Finset ℤ) = Λ.1
      rw [hΛeq]; congr 1; ext a; simp; omega
  rw [← hinj.tsum_eq hsupp]; refine tsum_congr fun j ↦ ?_
  change (isingPotential β J).potVar {0, ((n + j : ℕ) : ℤ)} = |β * J (n + j)|
  rw [isingPotential_potVar_pair β J (by omega : (0 : ℤ) ≠ ((n + j : ℕ) : ℤ)),
    show ((0 : ℤ) - ((n + j : ℕ) : ℤ)).natAbs = n + j by omega]
private lemma harmonic_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Ico 1 (M + 1), (m : ℝ)⁻¹) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases k with _ | m
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega)]
      have hp1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hp2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hle := Real.log_le_log (div_pos hp1 hp2) <|
        (show ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = -((m + 2 : ℕ) : ℝ)⁻¹ + 1 by
          field_simp [hp2.ne']; push_cast; ring) ▸ Real.add_one_le_exp (-((m + 2 : ℕ) : ℝ)⁻¹)
      rw [Real.log_div hp1.ne' hp2.ne', Real.log_exp] at hle; linarith [ih (by omega : 1 ≤ m + 1)]
private lemma sum_range_two_mul_div_two (h : ℕ → ℝ) (M : ℕ) :
    (∑ k ∈ Finset.range (2 * M), h (k / 2)) = 2 * ∑ m ∈ Finset.range M, h m := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, show (2 * m) / 2 = m by omega,
      show (2 * m + 1) / 2 = m by omega]; ring
private lemma exp_neg_sum_tail_le_prod {β α : ℝ} (hβ : 0 < β) (hα : 1 < α) (n : ℕ) :
    Real.exp (-∑ k ∈ Finset.range (n + 1), 2 * β * tailPSeries α (k / 2 + 1)) ≤
      ∏ k ∈ Finset.range (n + 1),
        ratioInf (isingΛ k : Set ℤ) ((isingSpecSeq β α hβ hα).f 0) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun k _ ↦ ?_
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, ising_ratioInf_even hβ hα m,
      show (2 * m) / 2 = m by omega, tailPSeries]; exact le_of_eq (congrArg Real.exp (by ring))
  · rw [ising_ratioInf_odd hβ hα m, show (2 * m + 1) / 2 = m by omega, tailPSeries]
    exact Real.exp_le_exp.mpr (by linarith [show 0 ≤ β * ((m + 1 : ℕ) : ℝ) ^ (-α) by positivity])
private def cqToRuelle :
    {Λ : Finset ℤ // ∃ h : Λ.Nonempty, Λ.min' h = 0} → {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} :=
  fun Λ ↦ ⟨Λ.1, by obtain ⟨h, hm⟩ := Λ.2; have hm' := Finset.min'_mem Λ.1 h; rwa [hm] at hm'⟩
private lemma cqToRuelle_injective : Function.Injective cqToRuelle :=
  fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} → Finset ℤ) h)

/-- For $\alpha > 2$ and $\beta > 0$: Ruelle's sum, Coelho–Quas's sum, and the right-tail
variation series are all summable, and Berbee's series diverges. -/
theorem ising_ruelle_coelhoQuas_summable_of_gt_two {β α : ℝ} (hβ : 0 < β) (hα : 2 < α) :
    (Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦
      (finsetDiam Λ.1 : ℝ) * (isingPotential β (powerLawJ α)).potNorm Λ.1) ∧
    (Summable fun Λ : {Λ : Finset ℤ // ∃ h : Λ.Nonempty, Λ.min' h = 0} ↦
      (finsetDiam Λ.1 : ℝ) * (isingPotential β (powerLawJ α)).potNorm Λ.1) ∧
    (Summable fun n : ℕ ↦ (isingPotential β (powerLawJ α)).rightTailVar (n : ℤ)) ∧
    ¬ Summable fun n : ℕ ↦ ∏ k ∈ Finset.range (n + 1),
      ratioInf (isingΛ k : Set ℤ) ((isingSpecSeq β α hβ (by linarith)).f 0) := by
  have hα1 : 1 < α := by linarith
  have hnat : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (1 - α) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow (p := 1 - α) |>.mpr (by linarith))
  have hruelle : Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦
      (finsetDiam Λ.1 : ℝ) * (isingPotential β (powerLawJ α)).potNorm Λ.1 := by
    rw [summable_pair_mem_iff 0
      (fun Λ ↦ (finsetDiam Λ : ℝ) * (isingPotential β (powerLawJ α)).potNorm Λ) fun _ h ↦ by
        rw [isingPotential_potNorm_of_card_ne_two β (powerLawJ α) h, mul_zero]]
    refine ((summable_pair_site_of_nat (fun k ↦ (k : ℝ) ^ (1 - α)) hnat 0).mul_left
      (β / 2)).congr fun j ↦ ?_
    rw [finsetDiam_pair, isingPotential_potNorm_pair β (powerLawJ α) j.2.symm]
    have hnat0 : (0 - j.1).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
    have hpos : (0 : ℝ) < ((0 - j.1).natAbs : ℝ) := by positivity
    rw [powerLawJ_def, ite_eq_right_iff.mpr (fun h ↦ (hnat0 h).elim),
      abs_of_nonneg (by positivity), show (1 - α : ℝ) = 1 + (-α) by ring,
      Real.rpow_add hpos, Real.rpow_one]; ring
  have htail : Summable fun m : ℕ ↦ tailPSeries α (m + 1) := (summable_nat_add_iff 1).mp <|
    Summable.of_nonneg_of_le (fun _ ↦ tailPSeries_nonneg α _)
      (fun m ↦ tailPSeries_le_rpow_of_gt_two hα (by omega : 1 ≤ m + 1)) hnat
  have hrtv : Summable fun n : ℕ ↦ (isingPotential β (powerLawJ α)).rightTailVar (n : ℤ) :=
    (summable_nat_add_iff 1).mp <| (htail.mul_left β).congr fun n ↦ by
      rw [isingPotential_rightTailVar_eq β (powerLawJ α) (by omega : 1 ≤ n + 1), tailPSeries,
        ← tsum_mul_left]
      exact tsum_congr fun j ↦ by
        rw [show n + 1 + j = (n + j) + 1 by omega, powerLawJ_succ, abs_of_nonneg (by positivity)]
  refine ⟨hruelle, (hruelle.comp_injective cqToRuelle_injective).congr fun _ ↦ rfl, hrtv,
    fun hsum ↦ ?_⟩
  have hnn : ∀ k : ℕ, 0 ≤ 2 * β * tailPSeries α (k + 1) :=
    fun _ ↦ mul_nonneg (by linarith) (tailPSeries_nonneg α _)
  have hhalf : Summable fun k : ℕ ↦ 2 * β * tailPSeries α (k / 2 + 1) :=
    summable_of_sum_range_le (fun k ↦ hnn (k / 2))
      (c := 2 * ∑' m : ℕ, 2 * β * tailPSeries α (m + 1)) fun N ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : N ≤ 2 * N))
        fun k _ _ ↦ hnn (k / 2)).trans <| by
        rw [sum_range_two_mul_div_two (fun m ↦ 2 * β * tailPSeries α (m + 1)) N]
        exact mul_le_mul_of_nonneg_left
          ((htail.mul_left (2 * β)).sum_le_tsum (Finset.range N) fun m _ ↦ hnn m) (by norm_num)
  let M := ∑' k : ℕ, 2 * β * tailPSeries α (k / 2 + 1)
  linarith [Real.exp_pos (-M), ge_of_tendsto hsum.tendsto_atTop_zero <|
    Filter.Eventually.of_forall fun n ↦ (Real.exp_le_exp.mpr (neg_le_neg
      (hhalf.sum_le_tsum (Finset.range (n + 1)) fun k _ ↦ hnn (k / 2)))).trans
      (exp_neg_sum_tail_le_prod hβ hα1 n)]
/-- At the borderline exponent $\alpha = 2$, both Ruelle's sum and Coelho–Quas's sum diverge for
every $\beta > 0$. -/
theorem ising_ruelle_coelhoQuas_not_summable_at_two {β : ℝ} (hβ : 0 < β) :
    (¬ Summable fun Λ : {Λ : Finset ℤ // (0 : ℤ) ∈ Λ} ↦
      (finsetDiam Λ.1 : ℝ) * (isingPotential β (powerLawJ 2)).potNorm Λ.1) ∧
    (¬ Summable fun Λ : {Λ : Finset ℤ // ∃ h : Λ.Nonempty, Λ.min' h = 0} ↦
      (finsetDiam Λ.1 : ℝ) * (isingPotential β (powerLawJ 2)).potNorm Λ.1) := by
  have hcq : ¬ Summable fun Λ : {Λ : Finset ℤ // ∃ h : Λ.Nonempty, Λ.min' h = 0} ↦
      (finsetDiam Λ.1 : ℝ) * (isingPotential β (powerLawJ 2)).potNorm Λ.1 := fun hsum ↦ by
    let emb : ℕ → {Λ : Finset ℤ // ∃ h : Λ.Nonempty, Λ.min' h = 0} := fun n ↦
      ⟨{0, ((n + 1 : ℕ) : ℤ)}, ⟨Finset.insert_nonempty _ _, by rw [pair_min']; omega⟩⟩
    have hemb : Function.Injective emb := fun n₁ n₂ h ↦ by
      have hset : ({0, ((n₁ + 1 : ℕ) : ℤ)} : Finset ℤ) = {0, ((n₂ + 1 : ℕ) : ℤ)} :=
        congrArg Subtype.val h
      have hmem : ((n₁ + 1 : ℕ) : ℤ) ∈ ({0, ((n₂ + 1 : ℕ) : ℤ)} : Finset ℤ) := hset ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega
    have hcomp : Summable fun n : ℕ ↦ (β / 2) * ((n + 1 : ℕ) : ℝ)⁻¹ :=
      (hsum.comp_injective hemb).congr fun n ↦ by
        change (finsetDiam {0, ((n + 1 : ℕ) : ℤ)} : ℝ) *
            (isingPotential β (powerLawJ 2)).potNorm {0, ((n + 1 : ℕ) : ℤ)} = _
        rw [finsetDiam_pair,
          isingPotential_potNorm_pair β (powerLawJ 2) (by omega : (0 : ℤ) ≠ ((n + 1 : ℕ) : ℤ)),
          show ((0 : ℤ) - ((n + 1 : ℕ) : ℤ)).natAbs = n + 1 by omega, powerLawJ_succ,
          abs_of_nonneg (by positivity), show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (by positivity), Real.rpow_natCast]
        have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpos]
    exact Real.not_summable_natCast_inv
      ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).mp
        ((hcomp.mul_left (2 / β)).congr fun _ ↦ by field_simp [hβ.ne']))
  exact ⟨fun hsum ↦ hcq ((hsum.comp_injective cqToRuelle_injective).congr fun _ ↦ rfl), hcq⟩
/-- At $\alpha = 2$, Berbee's series diverges for all $0 < \beta \le 1/4$. -/
theorem ising_berbee_diverges_at_two {β : ℝ} (hβ : 0 < β) (hβ4 : β ≤ 1 / 4) :
    ¬ Summable fun n : ℕ ↦ ∏ k ∈ Finset.range (n + 1),
      ratioInf (isingΛ k : Set ℤ) ((isingSpecSeq β 2 hβ (by norm_num)).f 0) := by
  intro hsum; have hα : (1 : ℝ) < 2 := by norm_num
  let C : ℝ := 4 * β * tailPSeries 2 1 + 4 * β
  have hlow : ∀ n : ℕ, 2 ≤ n → Real.exp (-C) * (n : ℝ)⁻¹ ≤ ∏ k ∈ Finset.range (n + 1),
      ratioInf (isingΛ k : Set ℤ) ((isingSpecSeq β 2 hβ hα).f 0) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h2pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle1 : (∑ k ∈ Finset.range (n + 1), 2 * β * tailPSeries 2 (k / 2 + 1)) ≤
        2 * ∑ m ∈ Finset.range (n / 2 + 1), 2 * β * tailPSeries 2 (m + 1) := by
      rw [← sum_range_two_mul_div_two]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ ↦ mul_nonneg (by linarith) (tailPSeries_nonneg 2 _)
    have hsplit : (∑ m ∈ Finset.range (n / 2 + 1), 2 * β * tailPSeries 2 (m + 1)) =
        2 * β * tailPSeries 2 1 +
          ∑ m ∈ Finset.Ico 1 (n / 2 + 1), 2 * β * tailPSeries 2 (m + 1) := by
      rw [show Finset.range (n / 2 + 1) = insert 0 (Finset.Ico 1 (n / 2 + 1)) by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp)]
    have h1 : (∑ m ∈ Finset.Ico 1 (n / 2 + 1), tailPSeries 2 (m + 1)) ≤
        ∑ m ∈ Finset.Ico 1 (n / 2 + 1), (m : ℝ)⁻¹ :=
      Finset.sum_le_sum fun m hm ↦ tailPSeries_two_le_inv (Finset.mem_Ico.mp hm).1
    have hico : (∑ m ∈ Finset.Ico 1 (n / 2 + 1), 2 * β * tailPSeries 2 (m + 1)) ≤
        2 * β * (1 + Real.log ((n / 2 : ℕ) : ℝ)) := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
        (h1.trans (harmonic_le_one_add_log (by omega : 1 ≤ n / 2))) (by linarith)
    have hlog_mono := mul_le_mul_of_nonneg_left
      (Real.log_le_log h2pos (by exact_mod_cast Nat.div_le_self n 2 : ((n / 2 : ℕ) : ℝ) ≤ n))
      (by linarith : 0 ≤ 4 * β)
    have h4b : 4 * β * Real.log (n : ℝ) ≤ Real.log (n : ℝ) := by
      nlinarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)]
    refine le_trans ?_ (exp_neg_sum_tail_le_prod hβ hα n)
    rw [show (n : ℝ)⁻¹ = Real.exp (-Real.log (n : ℝ)) by rw [Real.exp_neg, Real.exp_log hn_pos],
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp only [C]; linarith)
  have hsum2 := (summable_nat_add_iff (f := fun n : ℕ ↦ ∏ k ∈ Finset.range (n + 1),
    ratioInf (isingΛ k : Set ℤ) ((isingSpecSeq β 2 hβ hα).f 0)) 2).mpr hsum
  have hinv_scaled : Summable fun n : ℕ ↦ Real.exp (-C) * ((n + 2 : ℕ) : ℝ)⁻¹ :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le (by positivity))
      (fun n ↦ hlow (n + 2) (by omega)) hsum2
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 2).mp
      ((hinv_scaled.mul_left (Real.exp C)).congr fun _ ↦ by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]))
/-- At $\alpha = 2$, any coupling with $|J(n)| \le n^{-2}$ satisfies the tail variation bound
$\mathrm{rightTailVar}(n) \le \beta n^{-1} + \beta n^{-2}$ with summable remainder
$\beta n^{-2}$, and the power-law Ising model satisfies the same bound on
$\log r_{(-\infty, n]}(f_0)$ (so Theorems 1.1 and 1.2 apply for every $0 < \beta < 1/2$). -/
theorem ising_hyp3_holds_at_two {β : ℝ} (hβ : 0 < β) {J : ℕ → ℝ}
    (hJ : ∀ n : ℕ, 1 ≤ n → |J n| ≤ ((n : ℝ) ^ (-2 : ℝ))) :
    (∀ n : ℕ, 1 ≤ n →
      (isingPotential β J).rightTailVar (n : ℤ) ≤ β / (n : ℝ) + β / ((n : ℝ) ^ 2)) ∧
    Summable (fun n : ℕ ↦ β / ((n : ℝ) ^ 2)) ∧
    (∀ n : ℕ, 1 ≤ n →
      Real.log (ratioSup (Set.Iic (n : ℤ)) ((isingSpecSeq β 2 hβ (by norm_num)).f 0)) ≤
        β / (n : ℝ) + β / ((n : ℝ) ^ 2)) := by
  refine ⟨fun n hn ↦ ?_,
    ((Real.summable_one_div_nat_pow (p := 2) |>.mpr (by norm_num)).mul_left β).congr fun _ ↦ by
      ring, fun n hn ↦ ?_⟩
  · rw [isingPotential_rightTailVar_eq β J hn]
    have hsum_rhs := (summable_tailPSeries (by norm_num : (1 : ℝ) < 2) n).mul_left β
    have hpt : ∀ j : ℕ, |β * J (n + j)| ≤ β * ((n + j : ℕ) : ℝ) ^ (-2 : ℝ) := fun j ↦ by
      rw [abs_mul, abs_of_pos hβ]; exact mul_le_mul_of_nonneg_left (hJ (n + j) (by omega)) hβ.le
    calc (∑' j : ℕ, |β * J (n + j)|)
        ≤ ∑' j : ℕ, β * ((n + j : ℕ) : ℝ) ^ (-2 : ℝ) :=
          (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt hsum_rhs).tsum_le_tsum hpt hsum_rhs
      _ = β * ((n : ℝ) ^ (-2 : ℝ) + tailPSeries 2 (n + 1)) := by
          rw [← tailPSeries_succ (by norm_num : (1 : ℝ) < 2) n, tailPSeries, tsum_mul_left]
      _ ≤ β * ((n : ℝ) ^ (-2 : ℝ) + (n : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (tailPSeries_two_le_inv hn)) hβ.le
      _ = β / (n : ℝ) + β / ((n : ℝ) ^ 2) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
            Real.rpow_natCast]; ring
  · rw [ising_ratioSup_Iic hβ (by norm_num) n, Real.log_exp]
    have hle : β * tailPSeries 2 (n + 1) ≤ β / (n : ℝ) := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (tailPSeries_two_le_inv hn) hβ.le
    simpa [tailPSeries] using hle.trans (le_add_of_nonneg_right (by positivity))

end RegimeComparisons

end Papers.arxiv_2504_15750
