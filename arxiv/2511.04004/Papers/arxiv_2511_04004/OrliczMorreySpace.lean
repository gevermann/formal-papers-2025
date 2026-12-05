module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hukmashabiyya Ariq Gumilar, Al Azhary
   Masta, Siti Fatimah, "Generalized Discrete Orlicz-Morrey Spaces", arXiv:2511.04004,
   https://arxiv.org/abs/2511.04004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteHarmonic.SymmCube
public import PaperLib.Analysis.NormedSpace.QuasiBanach
public import Papers.arxiv_2511_04004.YoungFunction

/-!
# Generalized Discrete Orlicz-Morrey Spaces $\ell_{\phi, \Phi_s}$ and Quasi-Norm Structure

This module defines the Morrey weight class $G_\phi$, the local Luxemburg-type functional
$\|x\|_{\phi, \Phi_s, m, N}$ over symmetric discrete intervals
$S_{m,N} = \{m - N, \dots, m + N\} \subset \mathbb{Z}$ (`MeasureTheory.discreteSymmInterval`),
the extended and real-valued generalized discrete Orlicz-Morrey norms
$\|\cdot\|_{\ell_{\phi, \Phi_s}}$, and the bundled sequence space `DiscreteOrliczMorreySpace`.
It establishes all local norm equivalences and proves that
$(\ell_{\phi, \Phi_s}, \|\cdot\|_{\ell_{\phi, \Phi_s}})$ is a quasi-normed space over $\mathbb{R}$
with modulus $K = 2^{1/s}$.

## Main declarations

* `Papers.arxiv_2511_04004.IsMorreyWeight`, `Papers.arxiv_2511_04004.isMorreyWeight_natCast`,
  `Papers.arxiv_2511_04004.not_isMorreyWeight_zero`,
  `Papers.arxiv_2511_04004.not_isMorreyWeight_sq`: the weight class $G_\phi$ of positive
  sequences $\phi(2N + 1) > 0$ nondecreasing in $N$ with $\phi(2N + 1)/(2N + 1)$ nonincreasing in
  $N$, canonical identity weight, and sharpness counterexamples.
* `Papers.arxiv_2511_04004.localOrliczMorreySum`,
  `Papers.arxiv_2511_04004.localOrliczMorreyNorm`: the local modular average and infimum
  functional $\|x\|_{\phi, \Phi_s, m, N}$ on $S_{m,N}$.
* `Papers.arxiv_2511_04004.discreteOrliczMorreyENorm`,
  `Papers.arxiv_2511_04004.MemDiscreteOrliczMorrey`,
  `Papers.arxiv_2511_04004.discreteOrliczMorreyNorm`,
  `Papers.arxiv_2511_04004.DiscreteOrliczMorreySpace`: extended norm, membership predicate,
  real norm, and bundled sequence space $\ell_{\phi, \Phi_s}$ with `AddCommGroup`, `Module ℝ`,
  `Norm`, and `Nontrivial` instances.
* `Papers.arxiv_2511_04004.localOrliczMorreySum_div_norm_le_one`,
  `Papers.arxiv_2511_04004.localOrliczMorreyNorm_le_one_iff`,
  `Papers.arxiv_2511_04004.forall_localOrliczMorreySum_le_one_iff_norm_eq_zero`,
  `Papers.arxiv_2511_04004.forall_localOrliczMorreySum_le_rpow_iff_norm_le_one`,
  `Papers.arxiv_2511_04004.localOrliczMorreySum_mul_eq_zero_iff_norm_eq_zero`: local modular
  characterizations and their Young-function specializations.
* `Papers.arxiv_2511_04004.localOrliczMorreyNorm_add_le_rpow_const`,
  `Papers.arxiv_2511_04004.DiscreteOrliczMorreySpace.isQuasiNorm`:
  quasi-triangle inequality and proof that $\|\cdot\|_{\ell_{\phi, \Phi_s}}$ is a
  $2^{1/s}$-quasi-norm (`NormedSpace.IsQuasiNorm`).

## Source correspondence

* `Template.tex` (Sections 2–3, `arXiv:2511.04004`):
  - Definition 2.9 (`Template.tex:156-165`), Definition 3.1 (`Template.tex:212-221`):
    `IsMorreyWeight`, `localOrliczMorreySum`, `localOrliczMorreyNorm`,
    `discreteOrliczMorreyENorm`, `MemDiscreteOrliczMorrey`, `discreteOrliczMorreyNorm`,
    `DiscreteOrliczMorreySpace`.
  - Lemmas 2.10–2.13 (`Template.tex:167-187`): `classicalLocalSum_div_norm_le_one`,
    `classicalLocalNorm_le_one_iff`, `forall_classicalLocalSum_le_one_iff_norm_eq_zero`,
    `classicalLocalSum_mul_eq_zero_iff_norm_eq_zero`.
  - Definitions 2.14–2.15 (`Template.tex:189-207`): `NormedSpace.IsQuasiNorm`
    (`PaperLib.Analysis.NormedSpace.QuasiBanach`).
  - Lemma 3.2 (`Template.tex:260-265`): `localOrliczMorreySum_div_norm_le_one`.
  - Lemma 3.3 (`Template.tex:278-283`): `localOrliczMorreyNorm_le_one_iff`.
  - Lemma 3.4 (`Template.tex:304-306`): `forall_localOrliczMorreySum_le_one_iff_norm_eq_zero`.
  - Lemma 3.5 (`Template.tex:336-338`): `forall_localOrliczMorreySum_le_rpow_iff_norm_le_one`.
  - Lemma 3.6 (`Template.tex:367-369`): `localOrliczMorreySum_mul_eq_zero_iff_norm_eq_zero`.
  - Theorem 3.7 (`Template.tex:396-524`): `localOrliczMorreyNorm_add_le_rpow_const`,
    `DiscreteOrliczMorreySpace.isQuasiNorm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_04004

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal Pointwise

/-! ### Morrey Weight Class $G_\phi$ and Local/Global Orlicz-Morrey Functionals -/

/-- The Morrey weight class `G_φ`: `φ (2 * N + 1) > 0` for all `N : ℕ`, `N ↦ φ (2 * N + 1)` is
monotone nondecreasing, and `N ↦ φ (2 * N + 1) / (2 * N + 1 : ℝ)` is antitone nonincreasing. -/
def IsMorreyWeight (φ : ℕ → ℝ) : Prop :=
  (∀ N : ℕ, 0 < φ (2 * N + 1)) ∧ Monotone (fun N : ℕ ↦ φ (2 * N + 1)) ∧
    Antitone (fun N : ℕ ↦ φ (2 * N + 1) / (2 * N + 1 : ℝ))

theorem isMorreyWeight_def (φ : ℕ → ℝ) :
    IsMorreyWeight φ =
      ((∀ N : ℕ, 0 < φ (2 * N + 1)) ∧ Monotone (fun N : ℕ ↦ φ (2 * N + 1)) ∧
        Antitone (fun N : ℕ ↦ φ (2 * N + 1) / (2 * N + 1 : ℝ))) :=
  rfl

@[simp, grind =]
theorem isMorreyWeight_iff (φ : ℕ → ℝ) :
    IsMorreyWeight φ ↔
      (∀ N : ℕ, 0 < φ (2 * N + 1)) ∧ Monotone (fun N : ℕ ↦ φ (2 * N + 1)) ∧
        Antitone (fun N : ℕ ↦ φ (2 * N + 1) / (2 * N + 1 : ℝ)) :=
  Iff.rfl

namespace IsMorreyWeight

variable {φ : ℕ → ℝ}

theorem pos (hφ : IsMorreyWeight φ) (N : ℕ) : 0 < φ (2 * N + 1) := hφ.1 N
theorem nonneg (hφ : IsMorreyWeight φ) (N : ℕ) : 0 ≤ φ (2 * N + 1) := (hφ.pos N).le
theorem monotone (hφ : IsMorreyWeight φ) : Monotone (fun N : ℕ ↦ φ (2 * N + 1)) := hφ.2.1
theorem antitone_div (hφ : IsMorreyWeight φ) :
    Antitone (fun N : ℕ ↦ φ (2 * N + 1) / (2 * N + 1 : ℝ)) :=
  hφ.2.2

/-- Upper bound `φ (2 * N + 1) / (2 * N + 1) ≤ φ 1` for every `N : ℕ`. -/
theorem div_le_apply_one (hφ : IsMorreyWeight φ) (N : ℕ) :
    φ (2 * N + 1) / (2 * N + 1 : ℝ) ≤ φ 1 := by
  have h := hφ.antitone_div (Nat.zero_le N)
  simpa using h

end IsMorreyWeight

/-- The canonical identity weight `n ↦ (n : ℝ)` (so `φ (2 * N + 1) = 2 * N + 1`) belongs to
`G_φ`. -/
theorem isMorreyWeight_natCast : IsMorreyWeight (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨fun N ↦ by positivity, ?_, fun M N _ ↦ ?_⟩
  · intro M N hMN
    dsimp only
    exact Nat.cast_le.2 (by omega)
  · have hM : (2 * M + 1 : ℝ) ≠ 0 := by positivity
    have hN : (2 * N + 1 : ℝ) ≠ 0 := by positivity
    simp [div_self hM, div_self hN]

/-- The zero sequence `n ↦ (0 : ℝ)` is not a Morrey weight since positivity fails at `N = 0`. -/
theorem not_isMorreyWeight_zero : ¬ IsMorreyWeight (fun _ : ℕ ↦ (0 : ℝ)) :=
  fun h ↦ (lt_irrefl (0 : ℝ)) (h.pos 0)

/-- The quadratic sequence `n ↦ (n : ℝ) ^ 2` is positive and monotone, yet fails the antitone
ratio condition `(2 * N + 1) ^ 2 / (2 * N + 1) = 2 * N + 1` at `N = 0 ≤ 1`. -/
theorem not_isMorreyWeight_sq : ¬ IsMorreyWeight (fun n : ℕ ↦ ((n : ℝ) ^ 2)) := by
  intro h
  have hle := h.antitone_div (Nat.zero_le 1)
  norm_num at hle

/-- The local modular average `(φ (2 * N + 1) / |S_{m,N}|) * ∑ k ∈ S_{m,N}, Φ (|x k| / b)`. -/
noncomputable def localOrliczMorreySum (φ : ℕ → ℝ) (Φ : ℝ → ℝ) (x : ℤ → ℝ)
    (m : ℤ) (N : ℕ) (b : ℝ) : ℝ :=
  (φ (2 * N + 1) / ((discreteSymmInterval m N).card : ℝ)) *
    ∑ k ∈ discreteSymmInterval m N, Φ (|x k| / b)

theorem localOrliczMorreySum_def (φ : ℕ → ℝ) (Φ : ℝ → ℝ) (x : ℤ → ℝ)
    (m : ℤ) (N : ℕ) (b : ℝ) :
    localOrliczMorreySum φ Φ x m N b =
      (φ (2 * N + 1) / ((discreteSymmInterval m N).card : ℝ)) *
        ∑ k ∈ discreteSymmInterval m N, Φ (|x k| / b) :=
  rfl

@[simp]
theorem localOrliczMorreySum_one (φ : ℕ → ℝ) (Φ : ℝ → ℝ) (x : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    localOrliczMorreySum φ Φ x m N 1 =
      (φ (2 * N + 1) / ((discreteSymmInterval m N).card : ℝ)) *
        ∑ k ∈ discreteSymmInterval m N, Φ |x k| := by
  simp [localOrliczMorreySum_def]

/-- The local Luxemburg-type functional
`‖x‖_{φ, Φ_s, m, N} = inf {b > 0 | localOrliczMorreySum φ Φ x m N b ≤ 1}`. -/
noncomputable def localOrliczMorreyNorm (φ : ℕ → ℝ) (Φ : ℝ → ℝ) (x : ℤ → ℝ)
    (m : ℤ) (N : ℕ) : ℝ :=
  sInf {b : ℝ | 0 < b ∧ localOrliczMorreySum φ Φ x m N b ≤ 1}

theorem localOrliczMorreyNorm_def (φ : ℕ → ℝ) (Φ : ℝ → ℝ) (x : ℤ → ℝ)
    (m : ℤ) (N : ℕ) :
    localOrliczMorreyNorm φ Φ x m N =
      sInf {b : ℝ | 0 < b ∧ localOrliczMorreySum φ Φ x m N b ≤ 1} :=
  rfl

/-- Extended `ℝ≥0∞`-valued generalized discrete Orlicz-Morrey norm
`‖x‖_{ℓ_{φ, Φ_s}} = sup_{m ∈ ℤ, N ∈ ℕ} ‖x‖_{φ, Φ_s, m, N}`. -/
noncomputable def discreteOrliczMorreyENorm (φ : ℕ → ℝ) (Φ : ℝ → ℝ) (x : ℤ → ℝ) : ℝ≥0∞ :=
  ⨆ (m : ℤ) (N : ℕ), ENNReal.ofReal (localOrliczMorreyNorm φ Φ x m N)

theorem discreteOrliczMorreyENorm_def (φ : ℕ → ℝ) (Φ : ℝ → ℝ) (x : ℤ → ℝ) :
    discreteOrliczMorreyENorm φ Φ x =
      ⨆ (m : ℤ) (N : ℕ), ENNReal.ofReal (localOrliczMorreyNorm φ Φ x m N) :=
  rfl

/-- Membership predicate for `ℓ_{φ, Φ_s}`: finiteness of the extended Orlicz-Morrey norm. -/
def MemDiscreteOrliczMorrey (φ : ℕ → ℝ) (Φ : ℝ → ℝ) (x : ℤ → ℝ) : Prop :=
  discreteOrliczMorreyENorm φ Φ x < ⊤

theorem memDiscreteOrliczMorrey_def (φ : ℕ → ℝ) (Φ : ℝ → ℝ) (x : ℤ → ℝ) :
    MemDiscreteOrliczMorrey φ Φ x = (discreteOrliczMorreyENorm φ Φ x < ⊤) :=
  rfl

@[simp, grind =]
theorem memDiscreteOrliczMorrey_iff (φ : ℕ → ℝ) (Φ : ℝ → ℝ) (x : ℤ → ℝ) :
    MemDiscreteOrliczMorrey φ Φ x ↔ discreteOrliczMorreyENorm φ Φ x < ⊤ :=
  Iff.rfl

/-- Real-valued generalized discrete Orlicz-Morrey norm
`(discreteOrliczMorreyENorm φ Φ x).toReal`. -/
noncomputable def discreteOrliczMorreyNorm (φ : ℕ → ℝ) (Φ : ℝ → ℝ) (x : ℤ → ℝ) : ℝ :=
  (discreteOrliczMorreyENorm φ Φ x).toReal

theorem discreteOrliczMorreyNorm_def (φ : ℕ → ℝ) (Φ : ℝ → ℝ) (x : ℤ → ℝ) :
    discreteOrliczMorreyNorm φ Φ x = (discreteOrliczMorreyENorm φ Φ x).toReal :=
  rfl

/-! ### Basic Properties of `localOrliczMorreySum` and `localOrliczMorreyNorm` -/

private lemma card_symmInterval_pos (m : ℤ) (N : ℕ) :
    (0 : ℝ) < ((discreteSymmInterval m N).card : ℝ) := by
  rw [card_discreteSymmInterval]
  positivity

private lemma coeff_pos {φ : ℕ → ℝ} (hφ : IsMorreyWeight φ) (m : ℤ) (N : ℕ) :
    0 < φ (2 * N + 1) / ((discreteSymmInterval m N).card : ℝ) :=
  div_pos (hφ.pos N) (card_symmInterval_pos m N)

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun b ↦ ∑ i ∈ s, f i b) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem localOrliczMorreySum_nonneg {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) (x : ℤ → ℝ)
    (m : ℤ) (N : ℕ) {b : ℝ} (hb : 0 < b) :
    0 ≤ localOrliczMorreySum φ Φ x m N b := by
  rw [localOrliczMorreySum_def]
  refine mul_nonneg (coeff_pos hφ m N).le (Finset.sum_nonneg fun k _ ↦ ?_)
  exact hΦ.nonneg (div_nonneg (abs_nonneg (x k)) hb.le)

theorem localOrliczMorreySum_anti {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) (x : ℤ → ℝ)
    (m : ℤ) (N : ℕ) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    localOrliczMorreySum φ Φ x m N b₂ ≤ localOrliczMorreySum φ Φ x m N b₁ := by
  have hb₂ : 0 < b₂ := hb₁.trans_le hb
  rw [localOrliczMorreySum_def, localOrliczMorreySum_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (coeff_pos hφ m N).le
  exact hΦ.monotoneOn (div_nonneg (abs_nonneg _) hb₂.le) (div_nonneg (abs_nonneg _) hb₁.le)
    (div_le_div_of_nonneg_left (abs_nonneg _) hb₁ hb)

/-- For every sequence `x : ℤ → ℝ`, `m ∈ ℤ`, and `N ∈ ℕ`, there exists `b > 0` such that
`localOrliczMorreySum φ Φ x m N b ≤ 1`. -/
theorem exists_pos_localOrliczMorreySum_le_one {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsSYoungFunction s Φ) (x : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∃ b > 0, localOrliczMorreySum φ Φ x m N b ≤ 1 := by
  have htend : Tendsto (fun b : ℝ ↦ localOrliczMorreySum φ Φ x m N b) atTop (𝓝 0) := by
    have hsum : Tendsto (fun b : ℝ ↦ ∑ k ∈ discreteSymmInterval m N, Φ (|x k| / b)) atTop (𝓝 0) :=
      tendsto_finset_sum_zero (discreteSymmInterval m N) fun k _ ↦
        hΦ.tendsto_div_atTop_zero (abs_nonneg (x k))
    simpa [localOrliczMorreySum_def] using hsum.const_mul
      (φ (2 * N + 1) / ((discreteSymmInterval m N).card : ℝ))
  have hev : ∀ᶠ b : ℝ in atTop, localOrliczMorreySum φ Φ x m N b < 1 :=
    (tendsto_order.1 htend).2 1 zero_lt_one
  obtain ⟨B, hB⟩ := eventually_atTop.1 hev
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left 1 B), (hB (max 1 B) (le_max_right 1 B)).le⟩

/-- Nonnegativity of `localOrliczMorreyNorm`. -/
theorem localOrliczMorreyNorm_nonneg (φ : ℕ → ℝ) (Φ : ℝ → ℝ) (x : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    0 ≤ localOrliczMorreyNorm φ Φ x m N :=
  Real.sInf_nonneg fun _ hb ↦ hb.1.le

/-- Any `b > 0` with `localOrliczMorreySum φ Φ x m N b ≤ 1` bounds `localOrliczMorreyNorm` above. -/
theorem localOrliczMorreyNorm_le_of_sum_le_one (φ : ℕ → ℝ) (Φ : ℝ → ℝ) (x : ℤ → ℝ)
    (m : ℤ) (N : ℕ) {b : ℝ} (hb : 0 < b) (hsum : localOrliczMorreySum φ Φ x m N b ≤ 1) :
    localOrliczMorreyNorm φ Φ x m N ≤ b :=
  csInf_le ⟨0, fun _ h' ↦ h'.1.le⟩ ⟨hb, hsum⟩

/-- Strict upper bound `localOrliczMorreyNorm < b` implies `localOrliczMorreySum ≤ 1` at `b`. -/
theorem localOrliczMorreySum_le_one_of_norm_lt {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) {x : ℤ → ℝ} {m : ℤ} {N : ℕ}
    {b : ℝ} (hlt : localOrliczMorreyNorm φ Φ x m N < b) :
    localOrliczMorreySum φ Φ x m N b ≤ 1 := by
  obtain ⟨b₀, hb₀, hsum₀⟩ := exists_pos_localOrliczMorreySum_le_one hΦ x m N
  have hne : {b : ℝ | 0 < b ∧ localOrliczMorreySum φ Φ x m N b ≤ 1}.Nonempty :=
    ⟨b₀, hb₀, hsum₀⟩
  obtain ⟨b₁, hb₁_mem, hb₁_lt⟩ := exists_lt_of_csInf_lt hne hlt
  exact (localOrliczMorreySum_anti hφ hΦ x m N hb₁_mem.1 hb₁_lt.le).trans hb₁_mem.2

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Local Modular Equivalences (Lemmas 3.2–3.6 and Lemmas 2.10–2.13) -/

/-- **Lemma 3.2**: If `‖x‖_{φ, Φ_s, m, N} ≠ 0`, then
`localOrliczMorreySum φ Φ x m N ‖x‖_{φ, Φ_s, m, N} ≤ 1`. -/
theorem localOrliczMorreySum_div_norm_le_one {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) (x : ℤ → ℝ) (m : ℤ) (N : ℕ)
    (hne : localOrliczMorreyNorm φ Φ x m N ≠ 0) :
    localOrliczMorreySum φ Φ x m N (localOrliczMorreyNorm φ Φ x m N) ≤ 1 := by
  set L : ℝ := localOrliczMorreyNorm φ Φ x m N
  have hL_pos : 0 < L := lt_of_le_of_ne (localOrliczMorreyNorm_nonneg φ Φ x m N) (Ne.symm hne)
  have htend_seq : Tendsto (fun n : ℕ ↦ L + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 L) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := L)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hcont_sum :
      Tendsto (fun n : ℕ ↦ localOrliczMorreySum φ Φ x m N (L + (1 : ℝ) / ((n : ℝ) + 1)))
        atTop (𝓝 (localOrliczMorreySum φ Φ x m N L)) := by
    simp_rw [localOrliczMorreySum_def]
    refine tendsto_const_nhds.mul (tendsto_finset_sum_nhds (discreteSymmInterval m N) fun k _ ↦ ?_)
    have hdiv_tend :
        Tendsto (fun n : ℕ ↦ |x k| / (L + (1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (|x k| / L)) :=
      tendsto_const_nhds.div htend_seq hL_pos.ne'
    have hdiv_within :
        Tendsto (fun n : ℕ ↦ |x k| / (L + (1 : ℝ) / ((n : ℝ) + 1))) atTop
          (𝓝[Ici 0] (|x k| / L)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv_tend
        (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) (by positivity))
    exact ((hΦ.continuousOn (|x k| / L)
      (mem_Ici.2 (div_nonneg (abs_nonneg _) hL_pos.le))).tendsto).comp hdiv_within
  refine le_of_tendsto hcont_sum (Eventually.of_forall fun n ↦ ?_)
  exact localOrliczMorreySum_le_one_of_norm_lt hφ hΦ (lt_add_of_pos_right L (by positivity))

/-- **Lemma 3.3**: `‖x‖_{φ, Φ_s, m, N} ≤ 1` if and only if
`localOrliczMorreySum φ Φ x m N 1 ≤ 1`. -/
theorem localOrliczMorreyNorm_le_one_iff {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) (x : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    localOrliczMorreyNorm φ Φ x m N ≤ 1 ↔ localOrliczMorreySum φ Φ x m N 1 ≤ 1 := by
  refine ⟨fun hle ↦ ?_, localOrliczMorreyNorm_le_of_sum_le_one φ Φ x m N zero_lt_one⟩
  rcases eq_or_lt_of_le (localOrliczMorreyNorm_nonneg φ Φ x m N) with h0 | hpos
  · exact localOrliczMorreySum_le_one_of_norm_lt hφ hΦ (h0 ▸ zero_lt_one)
  · exact (localOrliczMorreySum_anti hφ hΦ x m N hpos hle).trans
      (localOrliczMorreySum_div_norm_le_one hφ hΦ x m N hpos.ne')

/-- **Lemma 3.4**: `(∀ b > 0, localOrliczMorreySum φ Φ x m N b ≤ 1)` if and only if
`‖x‖_{φ, Φ_s, m, N} = 0`. -/
theorem forall_localOrliczMorreySum_le_one_iff_norm_eq_zero {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) (x : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    (∀ b > 0, localOrliczMorreySum φ Φ x m N b ≤ 1) ↔
      localOrliczMorreyNorm φ Φ x m N = 0 := by
  refine ⟨fun hall ↦ ?_, fun h0 b hb ↦ ?_⟩
  · refine le_antisymm ?_ (localOrliczMorreyNorm_nonneg φ Φ x m N)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact localOrliczMorreyNorm_le_of_sum_le_one φ Φ x m N hε (hall ε hε)
  · exact localOrliczMorreySum_le_one_of_norm_lt hφ hΦ (h0 ▸ hb)

/-- **Lemma 3.5**: `(∀ b ≥ 1, localOrliczMorreySum φ Φ x m N b ≤ 1 / b ^ s)` if and only if
`‖x‖_{φ, Φ_s, m, N} ≤ 1`. -/
theorem forall_localOrliczMorreySum_le_rpow_iff_norm_le_one {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) (x : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    (∀ b ≥ 1, localOrliczMorreySum φ Φ x m N b ≤ 1 / b ^ s) ↔
      localOrliczMorreyNorm φ Φ x m N ≤ 1 := by
  refine ⟨fun hall ↦ ?_, fun hle b hb ↦ ?_⟩
  · rw [localOrliczMorreyNorm_le_one_iff hφ hΦ]
    have h1 := hall 1 le_rfl
    simpa only [Real.one_rpow, div_one] using h1
  · have hscale : localOrliczMorreySum φ Φ x m N b ≤
        (1 / b ^ s) * localOrliczMorreySum φ Φ x m N 1 := by
      rw [localOrliczMorreySum_def, localOrliczMorreySum_def]
      calc (φ (2 * N + 1) / ((discreteSymmInterval m N).card : ℝ)) *
            ∑ k ∈ discreteSymmInterval m N, Φ (|x k| / b)
          ≤ (φ (2 * N + 1) / ((discreteSymmInterval m N).card : ℝ)) *
              ∑ k ∈ discreteSymmInterval m N, (1 / b ^ s) * Φ (|x k| / 1) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (coeff_pos hφ m N).le
            rw [div_one, one_div, inv_mul_eq_div]
            exact hΦ.map_div_le (abs_nonneg (x k)) hb
        _ = (1 / b ^ s) * ((φ (2 * N + 1) / ((discreteSymmInterval m N).card : ℝ)) *
              ∑ k ∈ discreteSymmInterval m N, Φ (|x k| / 1)) := by
            rw [← Finset.mul_sum]; ring
    have h1 : localOrliczMorreySum φ Φ x m N 1 ≤ 1 :=
      (localOrliczMorreyNorm_le_one_iff hφ hΦ x m N).1 hle
    exact hscale.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _))

/-- **Lemma 3.6 (pointwise in `a > 0`)**: for each `a > 0`,
`(φ (2 * N + 1) / |S_{m,N}|) * ∑ k ∈ S_{m,N}, Φ (a * |x k|) = 0` if and only if
`‖x‖_{φ, Φ_s, m, N} = 0`. -/
theorem localOrliczMorreySum_mul_eq_zero_iff_norm_eq_zero {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) (x : ℤ → ℝ) (m : ℤ) (N : ℕ)
    {a : ℝ} (ha : 0 < a) :
    (φ (2 * N + 1) / ((discreteSymmInterval m N).card : ℝ)) *
      ∑ k ∈ discreteSymmInterval m N, Φ (a * |x k|) = 0 ↔
        localOrliczMorreyNorm φ Φ x m N = 0 := by
  have hc_pos : 0 < φ (2 * N + 1) / ((discreteSymmInterval m N).card : ℝ) := coeff_pos hφ m N
  refine ⟨fun hsum ↦ ?_, fun h0 ↦ ?_⟩
  · rw [mul_eq_zero, or_iff_right hc_pos.ne'] at hsum
    have hterm : ∀ k ∈ discreteSymmInterval m N, Φ (a * |x k|) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        hΦ.nonneg (mul_nonneg ha.le (abs_nonneg _))).1 hsum
    have hx0 : ∀ k ∈ discreteSymmInterval m N, x k = 0 := fun k hk ↦ by
      have h0' := (hΦ.eq_zero_iff (mul_nonneg ha.le (abs_nonneg (x k)))).1 (hterm k hk)
      rw [mul_eq_zero, or_iff_right ha.ne', abs_eq_zero] at h0'
      exact h0'
    rw [← forall_localOrliczMorreySum_le_one_iff_norm_eq_zero hφ hΦ]
    intro b hb
    rw [localOrliczMorreySum_def]
    have hzero_sum : ∑ k ∈ discreteSymmInterval m N, Φ (|x k| / b) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [hx0 k hk, hΦ.map_zero]
    rw [hzero_sum, mul_zero]
    exact zero_le_one
  · rw [← forall_localOrliczMorreySum_le_one_iff_norm_eq_zero hφ hΦ] at h0
    set M : ℝ := ((discreteSymmInterval m N).card : ℝ) / φ (2 * N + 1) + 1
    have hM_pos : 0 < M :=
      add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) (hφ.nonneg N)) zero_lt_one
    have hterm : ∀ k ∈ discreteSymmInterval m N, Φ (a * |x k|) = 0 := fun k hk ↦ by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        (hΦ.nonneg (mul_nonneg ha.le (abs_nonneg _)))
      rw [zero_add]
      have hεM : 0 < ε / M := div_pos hε hM_pos
      set δ : ℝ := min (1 / 2) ((ε / M) ^ (1 / s))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos hεM (1 / s))
      have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hb_pos : 0 < δ / a := div_pos hδ_pos ha
      have hsum_le1 : localOrliczMorreySum φ Φ x m N (δ / a) ≤ 1 := h0 (δ / a) hb_pos
      have hsingle : Φ (|x k| / (δ / a)) ≤ M := by
        have hle := Finset.single_le_sum
          (fun j _ ↦ hΦ.nonneg (div_nonneg (abs_nonneg (x j)) hb_pos.le)) hk
        rw [localOrliczMorreySum_def, ← le_div_iff₀' hc_pos, one_div, inv_div] at hsum_le1
        linarith
      have harg : a * |x k| = δ * (|x k| / (δ / a)) := by field_simp [ha.ne', hδ_pos.ne']
      have hδs : δ ^ s ≤ ε / M := by
        calc δ ^ s ≤ ((ε / M) ^ (1 / s)) ^ s :=
              Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hΦ.s_pos.le
          _ = ε / M := by
              rw [← Real.rpow_mul hεM.le, one_div_mul_cancel hΦ.s_pos.ne', Real.rpow_one]
      calc Φ (a * |x k|)
          = Φ (δ * (|x k| / (δ / a))) := by rw [harg]
        _ ≤ δ ^ s * Φ (|x k| / (δ / a)) :=
            hΦ.map_mul_le (div_nonneg (abs_nonneg _) hb_pos.le) hδ_pos.le hδ_le1
        _ ≤ (ε / M) * M := mul_le_mul hδs hsingle
            (hΦ.nonneg (div_nonneg (abs_nonneg _) hb_pos.le)) hεM.le
        _ = ε := div_mul_cancel₀ ε hM_pos.ne'
    rw [Finset.sum_eq_zero hterm, mul_zero]

/-! ### Classical Discrete Orlicz-Morrey Corollaries ($s = 1$, Lemmas 2.10–2.13) -/

/-- **Lemma 2.10** ($s = 1$): If `Φ` is a Young function and `‖x‖_{φ, Φ, m, N} ≠ 0`, then
`localOrliczMorreySum φ Φ x m N ‖x‖_{φ, Φ, m, N} ≤ 1`. -/
theorem classicalLocalSum_div_norm_le_one {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsYoungFunction Φ) (x : ℤ → ℝ) (m : ℤ) (N : ℕ)
    (hne : localOrliczMorreyNorm φ Φ x m N ≠ 0) :
    localOrliczMorreySum φ Φ x m N (localOrliczMorreyNorm φ Φ x m N) ≤ 1 :=
  localOrliczMorreySum_div_norm_le_one hφ hΦ.isSYoungFunction_one x m N hne

/-- **Lemma 2.11** ($s = 1$): For a Young function `Φ`, `‖x‖_{φ, Φ, m, N} ≤ 1` if and only if
`localOrliczMorreySum φ Φ x m N 1 ≤ 1`. -/
theorem classicalLocalNorm_le_one_iff {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsYoungFunction Φ) (x : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    localOrliczMorreyNorm φ Φ x m N ≤ 1 ↔ localOrliczMorreySum φ Φ x m N 1 ≤ 1 :=
  localOrliczMorreyNorm_le_one_iff hφ hΦ.isSYoungFunction_one x m N

/-- **Lemma 2.12** ($s = 1$): For a Young function `Φ`,
`(∀ b > 0, localOrliczMorreySum φ Φ x m N b ≤ 1)` if and only if `‖x‖_{φ, Φ, m, N} = 0`. -/
theorem forall_classicalLocalSum_le_one_iff_norm_eq_zero {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsYoungFunction Φ) (x : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    (∀ b > 0, localOrliczMorreySum φ Φ x m N b ≤ 1) ↔
      localOrliczMorreyNorm φ Φ x m N = 0 :=
  forall_localOrliczMorreySum_le_one_iff_norm_eq_zero hφ hΦ.isSYoungFunction_one x m N

/-- **Lemma 2.13** ($s = 1$): For a Young function `Φ` and `a > 0`,
`(φ (2 * N + 1) / |S_{m,N}|) * ∑ k ∈ S_{m,N}, Φ (a * |x k|) = 0` if and only if
`‖x‖_{φ, Φ, m, N} = 0`. -/
theorem classicalLocalSum_mul_eq_zero_iff_norm_eq_zero {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsYoungFunction Φ) (x : ℤ → ℝ) (m : ℤ) (N : ℕ)
    {a : ℝ} (ha : 0 < a) :
    (φ (2 * N + 1) / ((discreteSymmInterval m N).card : ℝ)) *
      ∑ k ∈ discreteSymmInterval m N, Φ (a * |x k|) = 0 ↔
        localOrliczMorreyNorm φ Φ x m N = 0 :=
  localOrliczMorreySum_mul_eq_zero_iff_norm_eq_zero hφ hΦ.isSYoungFunction_one x m N ha

/-! ### Extended/Real Norm Axioms and Quasi-Triangle Inequality (Theorem 3.7) -/

theorem discreteOrliczMorreyNorm_nonneg (φ : ℕ → ℝ) (Φ : ℝ → ℝ) (x : ℤ → ℝ) :
    0 ≤ discreteOrliczMorreyNorm φ Φ x :=
  ENNReal.toReal_nonneg

theorem ofReal_localOrliczMorreyNorm_le_enorm (φ : ℕ → ℝ) (Φ : ℝ → ℝ) (x : ℤ → ℝ)
    (m : ℤ) (N : ℕ) :
    ENNReal.ofReal (localOrliczMorreyNorm φ Φ x m N) ≤ discreteOrliczMorreyENorm φ Φ x :=
  le_iSup₂ (f := fun (m : ℤ) (N : ℕ) ↦ ENNReal.ofReal (localOrliczMorreyNorm φ Φ x m N)) m N

theorem localOrliczMorreyNorm_le_norm {φ : ℕ → ℝ} {Φ : ℝ → ℝ} {x : ℤ → ℝ}
    (hx : MemDiscreteOrliczMorrey φ Φ x) (m : ℤ) (N : ℕ) :
    localOrliczMorreyNorm φ Φ x m N ≤ discreteOrliczMorreyNorm φ Φ x := by
  have h := ENNReal.toReal_mono hx.ne (ofReal_localOrliczMorreyNorm_le_enorm φ Φ x m N)
  rwa [ENNReal.toReal_ofReal (localOrliczMorreyNorm_nonneg φ Φ x m N)] at h

theorem discreteOrliczMorreyENorm_zero {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) :
    discreteOrliczMorreyENorm φ Φ 0 = 0 := by
  rw [discreteOrliczMorreyENorm_def]
  refine le_antisymm (iSup₂_le fun m N ↦ ?_) bot_le
  have h0 : localOrliczMorreyNorm φ Φ 0 m N = 0 := by
    rw [← localOrliczMorreySum_mul_eq_zero_iff_norm_eq_zero hφ hΦ 0 m N zero_lt_one]
    simp [hΦ.map_zero]
  simp [h0]

theorem discreteOrliczMorreyNorm_zero {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) :
    discreteOrliczMorreyNorm φ Φ 0 = 0 := by
  rw [discreteOrliczMorreyNorm_def, discreteOrliczMorreyENorm_zero hφ hΦ, ENNReal.toReal_zero]

theorem memDiscreteOrliczMorrey_zero {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) :
    MemDiscreteOrliczMorrey φ Φ 0 := by
  rw [MemDiscreteOrliczMorrey, discreteOrliczMorreyENorm_zero hφ hΦ]
  exact ENNReal.zero_lt_top

theorem discreteOrliczMorreyENorm_eq_zero_iff {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) (x : ℤ → ℝ) :
    discreteOrliczMorreyENorm φ Φ x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ h ▸ discreteOrliczMorreyENorm_zero hφ hΦ⟩
  have hk0 : ENNReal.ofReal (localOrliczMorreyNorm φ Φ x k 0) = 0 :=
    le_antisymm (h ▸ ofReal_localOrliczMorreyNorm_le_enorm φ Φ x k 0) bot_le
  rw [ENNReal.ofReal_eq_zero] at hk0
  have hnorm0 : localOrliczMorreyNorm φ Φ x k 0 = 0 :=
    le_antisymm hk0 (localOrliczMorreyNorm_nonneg φ Φ x k 0)
  have hsum0 :=
    (localOrliczMorreySum_mul_eq_zero_iff_norm_eq_zero hφ hΦ x k 0 zero_lt_one).2 hnorm0
  simp only [discreteSymmInterval_zero, Finset.sum_singleton, one_mul, mul_eq_zero,
    div_eq_zero_iff] at hsum0
  rcases hsum0 with (hφ0 | hcard0) | hΦ0
  · exact absurd hφ0 (hφ.pos 0).ne'
  · exact absurd hcard0 (by simp)
  · exact abs_eq_zero.1 ((hΦ.eq_zero_iff (abs_nonneg (x k))).1 hΦ0)

theorem discreteOrliczMorreyNorm_eq_zero_iff {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) {x : ℤ → ℝ}
    (hx : MemDiscreteOrliczMorrey φ Φ x) :
    discreteOrliczMorreyNorm φ Φ x = 0 ↔ x = 0 := by
  rw [discreteOrliczMorreyNorm_def, ENNReal.toReal_eq_zero_iff, or_iff_left hx.ne,
    discreteOrliczMorreyENorm_eq_zero_iff hφ hΦ]

theorem localOrliczMorreyNorm_smul {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsSYoungFunction s Φ) (a : ℝ) (x : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    localOrliczMorreyNorm φ Φ (a • x) m N = |a| * localOrliczMorreyNorm φ Φ x m N := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul, localOrliczMorreyNorm_def, abs_zero, zero_mul]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (Real.sInf_nonneg fun _ hb ↦ hb.1.le)
    rw [zero_add]
    exact csInf_le ⟨0, fun _ hb ↦ hb.1.le⟩
      ⟨hε, by simp [localOrliczMorreySum_def, hΦ.map_zero]⟩
  · have hapos : 0 < |a| := abs_pos.2 ha
    set Sx : Set ℝ := {c : ℝ | 0 < c ∧ localOrliczMorreySum φ Φ x m N c ≤ 1}
    set Sax : Set ℝ := {b : ℝ | 0 < b ∧ localOrliczMorreySum φ Φ (a • x) m N b ≤ 1}
    have hsum_eq : ∀ c : ℝ,
        localOrliczMorreySum φ Φ (a • x) m N (|a| * c) = localOrliczMorreySum φ Φ x m N c := by
      intro c
      rw [localOrliczMorreySum_def, localOrliczMorreySum_def]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      rw [mul_div_mul_left _ _ hapos.ne']
    have hset : Sax = |a| • Sx := by
      ext b
      simp only [Sax, Sx, Set.mem_smul_set, smul_eq_mul, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hb, hsum⟩ ↦ ⟨b / |a|, ⟨div_pos hb hapos, ?_⟩, mul_div_cancel₀ b hapos.ne'⟩,
        fun ⟨c, ⟨hc, hsum⟩, hEq⟩ ↦ ?_⟩
      · rwa [← hsum_eq (b / |a|), mul_div_cancel₀ b hapos.ne']
      · subst hEq
        exact ⟨mul_pos hapos hc, (hsum_eq c).trans_le hsum⟩
    rw [localOrliczMorreyNorm_def, localOrliczMorreyNorm_def]
    change sInf Sax = |a| * sInf Sx
    rw [hset, Real.sInf_smul_of_nonneg hapos.le, smul_eq_mul]

theorem discreteOrliczMorreyENorm_smul {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsSYoungFunction s Φ) (a : ℝ) (x : ℤ → ℝ) :
    discreteOrliczMorreyENorm φ Φ (a • x) =
      ENNReal.ofReal |a| * discreteOrliczMorreyENorm φ Φ x := by
  rw [discreteOrliczMorreyENorm_def, discreteOrliczMorreyENorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun m ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun N ↦ ?_
  rw [localOrliczMorreyNorm_smul hΦ, ENNReal.ofReal_mul (abs_nonneg a)]

theorem discreteOrliczMorreyNorm_smul {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsSYoungFunction s Φ) (a : ℝ) (x : ℤ → ℝ) :
    discreteOrliczMorreyNorm φ Φ (a • x) = |a| * discreteOrliczMorreyNorm φ Φ x := by
  rw [discreteOrliczMorreyNorm_def, discreteOrliczMorreyENorm_smul hΦ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg a), discreteOrliczMorreyNorm_def]

theorem MemDiscreteOrliczMorrey.smul {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsSYoungFunction s Φ) (a : ℝ) {x : ℤ → ℝ} (hx : MemDiscreteOrliczMorrey φ Φ x) :
    MemDiscreteOrliczMorrey φ Φ (a • x) := by
  rw [MemDiscreteOrliczMorrey, discreteOrliczMorreyENorm_smul hΦ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx

/-- The sharp local quasi-triangle ratio `C = (X ^ s + Y ^ s) / (X + Y) ^ s` lies in `[1, 2)`
whenever `X > 0`, `Y > 0`, and `0 < s ≤ 1`. -/
theorem localQuasiConstant_mem_Ico {s X Y : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hX : 0 < X) (hY : 0 < Y) :
    1 ≤ (X ^ s + Y ^ s) / (X + Y) ^ s ∧ (X ^ s + Y ^ s) / (X + Y) ^ s < 2 := by
  have hXY : 0 < X + Y := add_pos hX hY
  have hX_lt1 : X / (X + Y) < 1 := (div_lt_one hXY).2 (lt_add_of_pos_right X hY)
  have hY_lt1 : Y / (X + Y) < 1 := (div_lt_one hXY).2 (lt_add_of_pos_left Y hX)
  have hX_le : X / (X + Y) ≤ (X / (X + Y)) ^ s := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos hX hXY) hX_lt1.le hs1
  have hY_le : Y / (X + Y) ≤ (Y / (X + Y)) ^ s := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos hY hXY) hY_lt1.le hs1
  have hX_lt : (X / (X + Y)) ^ s < 1 := Real.rpow_lt_one (div_nonneg hX.le hXY.le) hX_lt1 hs0
  have hY_lt : (Y / (X + Y)) ^ s < 1 := Real.rpow_lt_one (div_nonneg hY.le hXY.le) hY_lt1 hs0
  rw [Real.div_rpow hX.le hXY.le] at hX_le hX_lt
  rw [Real.div_rpow hY.le hXY.le] at hY_le hY_lt
  refine ⟨?_, ?_⟩
  · have hsum : (X + Y) / (X + Y) ≤ (X ^ s + Y ^ s) / (X + Y) ^ s := by
      rw [add_div, add_div]; exact add_le_add hX_le hY_le
    rwa [div_self hXY.ne'] at hsum
  · rw [add_div]
    linarith

/-- Local quasi-triangle inequality at `(m, N)` with uniform constant `2 ^ (1 / s)`:
`‖x + y‖_{φ, Φ_s, m, N} ≤ 2 ^ (1 / s) * (‖x‖_{φ, Φ_s, m, N} + ‖y‖_{φ, Φ_s, m, N})`. -/
theorem localOrliczMorreyNorm_add_le_rpow_const {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) (x y : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    localOrliczMorreyNorm φ Φ (x + y) m N ≤
      (2 : ℝ) ^ (1 / s) *
        (localOrliczMorreyNorm φ Φ x m N + localOrliczMorreyNorm φ Φ y m N) := by
  set X : ℝ := localOrliczMorreyNorm φ Φ x m N
  set Y : ℝ := localOrliczMorreyNorm φ Φ y m N
  have hX0 : 0 ≤ X := localOrliczMorreyNorm_nonneg φ Φ x m N
  have hY0 : 0 ≤ Y := localOrliczMorreyNorm_nonneg φ Φ y m N
  have hK_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / s) :=
    Real.one_le_rpow one_le_two (one_div_nonneg.2 hΦ.s_pos.le)
  rcases eq_or_lt_of_le hX0 with hX_eq | hX_pos
  · have hsum0 :=
      (localOrliczMorreySum_mul_eq_zero_iff_norm_eq_zero hφ hΦ x m N zero_lt_one).2 hX_eq.symm
    rw [mul_eq_zero, or_iff_right (coeff_pos hφ m N).ne'] at hsum0
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      hΦ.nonneg (mul_nonneg zero_le_one (abs_nonneg _))).1 hsum0
    have hx_zero : ∀ k ∈ discreteSymmInterval m N, x k = 0 := fun k hk ↦ by
      have h0' := (hΦ.eq_zero_iff (mul_nonneg zero_le_one (abs_nonneg (x k)))).1 (hterm k hk)
      simpa using h0'
    have hnorm_eq : localOrliczMorreyNorm φ Φ (x + y) m N = Y := by
      change localOrliczMorreyNorm φ Φ (x + y) m N = localOrliczMorreyNorm φ Φ y m N
      rw [localOrliczMorreyNorm_def, localOrliczMorreyNorm_def]
      congr 2; ext b; simp only [and_congr_right_iff]; intro _
      have hsum_eq : ∑ k ∈ discreteSymmInterval m N, Φ (|(x + y) k| / b) =
          ∑ k ∈ discreteSymmInterval m N, Φ (|y k| / b) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [hx_zero k hk]
      simp only [localOrliczMorreySum_def, hsum_eq]
    rw [hnorm_eq, ← hX_eq, zero_add]
    exact le_mul_of_one_le_left hY0 hK_ge1
  · rcases eq_or_lt_of_le hY0 with hY_eq | hY_pos
    · have hsum0 :=
        (localOrliczMorreySum_mul_eq_zero_iff_norm_eq_zero hφ hΦ y m N zero_lt_one).2 hY_eq.symm
      rw [mul_eq_zero, or_iff_right (coeff_pos hφ m N).ne'] at hsum0
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        hΦ.nonneg (mul_nonneg zero_le_one (abs_nonneg _))).1 hsum0
      have hy_zero : ∀ k ∈ discreteSymmInterval m N, y k = 0 := fun k hk ↦ by
        have h0' := (hΦ.eq_zero_iff (mul_nonneg zero_le_one (abs_nonneg (y k)))).1 (hterm k hk)
        simpa using h0'
      have hnorm_eq : localOrliczMorreyNorm φ Φ (x + y) m N = X := by
        change localOrliczMorreyNorm φ Φ (x + y) m N = localOrliczMorreyNorm φ Φ x m N
        rw [localOrliczMorreyNorm_def, localOrliczMorreyNorm_def]
        congr 2; ext b; simp only [and_congr_right_iff]; intro _
        have hsum_eq : ∑ k ∈ discreteSymmInterval m N, Φ (|(x + y) k| / b) =
            ∑ k ∈ discreteSymmInterval m N, Φ (|x k| / b) :=
          Finset.sum_congr rfl fun k hk ↦ by simp [hy_zero k hk]
        simp only [localOrliczMorreySum_def, hsum_eq]
      rw [hnorm_eq, ← hY_eq, add_zero]
      exact le_mul_of_one_le_left hX0 hK_ge1
    · set C : ℝ := (X ^ s + Y ^ s) / (X + Y) ^ s
      obtain ⟨hC_ge1, hC_lt2⟩ := localQuasiConstant_mem_Ico hΦ.s_pos hΦ.s_le_one hX_pos hY_pos
      have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
      have hXY_pos : 0 < X + Y := add_pos hX_pos hY_pos
      set B₀ : ℝ := C ^ (1 / s) * (X + Y)
      have hB₀_pos : 0 < B₀ := mul_pos (Real.rpow_pos_of_pos hC_pos _) hXY_pos
      set a : ℝ := X / B₀
      set b : ℝ := Y / B₀
      have ha_pos : 0 < a := div_pos hX_pos hB₀_pos
      have hb_pos : 0 < b := div_pos hY_pos hB₀_pos
      have hab : a ^ s + b ^ s = 1 := by
        have hB₀s : B₀ ^ s = X ^ s + Y ^ s := by
          calc B₀ ^ s = (C ^ (1 / s)) ^ s * (X + Y) ^ s :=
                Real.mul_rpow (Real.rpow_nonneg hC_pos.le _) hXY_pos.le
            _ = C * (X + Y) ^ s := by
                rw [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hΦ.s_pos.ne', Real.rpow_one]
            _ = X ^ s + Y ^ s := div_mul_cancel₀ _ (Real.rpow_pos_of_pos hXY_pos s).ne'
        rw [Real.div_rpow hX_pos.le hB₀_pos.le, Real.div_rpow hY_pos.le hB₀_pos.le, ← add_div,
          hB₀s, div_self (add_pos (Real.rpow_pos_of_pos hX_pos s)
            (Real.rpow_pos_of_pos hY_pos s)).ne']
      have hsum_le1 : localOrliczMorreySum φ Φ (x + y) m N B₀ ≤ 1 := by
        have hpoint : ∀ k ∈ discreteSymmInterval m N,
            Φ (|(x + y) k| / B₀) ≤ a ^ s * Φ (|x k| / X) + b ^ s * Φ (|y k| / Y) := fun k _ ↦ by
          have habs : |(x + y) k| / B₀ ≤ a * (|x k| / X) + b * (|y k| / Y) := by
            have htri : |(x + y) k| ≤ |x k| + |y k| := abs_add_le (x k) (y k)
            calc |(x + y) k| / B₀ ≤ (|x k| + |y k|) / B₀ :=
                  div_le_div_of_nonneg_right htri hB₀_pos.le
              _ = a * (|x k| / X) + b * (|y k| / Y) := by
                  dsimp only [a, b]; field_simp [hX_pos.ne', hY_pos.ne', hB₀_pos.ne']
          have hrhs_nn : 0 ≤ a * (|x k| / X) + b * (|y k| / Y) :=
            add_nonneg (mul_nonneg ha_pos.le (div_nonneg (abs_nonneg _) hX_pos.le))
              (mul_nonneg hb_pos.le (div_nonneg (abs_nonneg _) hY_pos.le))
          exact (hΦ.monotoneOn (div_nonneg (abs_nonneg _) hB₀_pos.le) hrhs_nn habs).trans
            (hΦ.sConvexOn (div_nonneg (abs_nonneg _) hX_pos.le)
              (div_nonneg (abs_nonneg _) hY_pos.le) ha_pos.le hb_pos.le hab)
        have hX_sum : localOrliczMorreySum φ Φ x m N X ≤ 1 :=
          localOrliczMorreySum_div_norm_le_one hφ hΦ x m N hX_pos.ne'
        have hY_sum : localOrliczMorreySum φ Φ y m N Y ≤ 1 :=
          localOrliczMorreySum_div_norm_le_one hφ hΦ y m N hY_pos.ne'
        rw [localOrliczMorreySum_def]
        calc (φ (2 * N + 1) / ((discreteSymmInterval m N).card : ℝ)) *
              ∑ k ∈ discreteSymmInterval m N, Φ (|(x + y) k| / B₀)
            ≤ (φ (2 * N + 1) / ((discreteSymmInterval m N).card : ℝ)) *
                ∑ k ∈ discreteSymmInterval m N,
                  (a ^ s * Φ (|x k| / X) + b ^ s * Φ (|y k| / Y)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) (coeff_pos hφ m N).le
          _ = a ^ s * localOrliczMorreySum φ Φ x m N X +
                b ^ s * localOrliczMorreySum φ Φ y m N Y := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                localOrliczMorreySum_def, localOrliczMorreySum_def]
              ring
          _ ≤ a ^ s * 1 + b ^ s * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hX_sum (Real.rpow_nonneg ha_pos.le s))
                (mul_le_mul_of_nonneg_left hY_sum (Real.rpow_nonneg hb_pos.le s))
          _ = 1 := by linarith
      have hle_B₀ : localOrliczMorreyNorm φ Φ (x + y) m N ≤ B₀ :=
        localOrliczMorreyNorm_le_of_sum_le_one φ Φ (x + y) m N hB₀_pos hsum_le1
      have hC_rpow : C ^ (1 / s) ≤ (2 : ℝ) ^ (1 / s) :=
        Real.rpow_le_rpow hC_pos.le hC_lt2.le (one_div_nonneg.2 hΦ.s_pos.le)
      exact hle_B₀.trans (mul_le_mul_of_nonneg_right hC_rpow hXY_pos.le)

theorem discreteOrliczMorreyENorm_add_le {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) (x y : ℤ → ℝ) :
    discreteOrliczMorreyENorm φ Φ (x + y) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 / s)) *
        (discreteOrliczMorreyENorm φ Φ x + discreteOrliczMorreyENorm φ Φ y) := by
  refine iSup₂_le fun m N ↦ ?_
  have hloc := localOrliczMorreyNorm_add_le_rpow_const hφ hΦ x y m N
  have hK0 : 0 ≤ (2 : ℝ) ^ (1 / s) := Real.rpow_nonneg zero_le_two _
  calc ENNReal.ofReal (localOrliczMorreyNorm φ Φ (x + y) m N)
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / s) *
          (localOrliczMorreyNorm φ Φ x m N + localOrliczMorreyNorm φ Φ y m N)) :=
        ENNReal.ofReal_le_ofReal hloc
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / s)) *
          (ENNReal.ofReal (localOrliczMorreyNorm φ Φ x m N) +
            ENNReal.ofReal (localOrliczMorreyNorm φ Φ y m N)) := by
        rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_add
          (localOrliczMorreyNorm_nonneg φ Φ x m N) (localOrliczMorreyNorm_nonneg φ Φ y m N)]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / s)) *
          (discreteOrliczMorreyENorm φ Φ x + discreteOrliczMorreyENorm φ Φ y) := by
        gcongr
        · exact ofReal_localOrliczMorreyNorm_le_enorm φ Φ x m N
        · exact ofReal_localOrliczMorreyNorm_le_enorm φ Φ y m N

theorem MemDiscreteOrliczMorrey.add {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) {x y : ℤ → ℝ}
    (hx : MemDiscreteOrliczMorrey φ Φ x) (hy : MemDiscreteOrliczMorrey φ Φ y) :
    MemDiscreteOrliczMorrey φ Φ (x + y) :=
  (discreteOrliczMorreyENorm_add_le hφ hΦ x y).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hx, hy⟩))

theorem MemDiscreteOrliczMorrey.neg {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsSYoungFunction s Φ) {x : ℤ → ℝ} (hx : MemDiscreteOrliczMorrey φ Φ x) :
    MemDiscreteOrliczMorrey φ Φ (-x) := by
  have hneg : (-x : ℤ → ℝ) = (-1 : ℝ) • x := by ext k; simp
  rw [hneg]
  exact hx.smul hΦ (-1)

theorem MemDiscreteOrliczMorrey.sub {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) {x y : ℤ → ℝ}
    (hx : MemDiscreteOrliczMorrey φ Φ x) (hy : MemDiscreteOrliczMorrey φ Φ y) :
    MemDiscreteOrliczMorrey φ Φ (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hφ hΦ (hy.neg hΦ)

theorem discreteOrliczMorreyNorm_add_le {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) {x y : ℤ → ℝ}
    (hx : MemDiscreteOrliczMorrey φ Φ x) (hy : MemDiscreteOrliczMorrey φ Φ y) :
    discreteOrliczMorreyNorm φ Φ (x + y) ≤
      (2 : ℝ) ^ (1 / s) *
        (discreteOrliczMorreyNorm φ Φ x + discreteOrliczMorreyNorm φ Φ y) := by
  have hK0 : 0 ≤ (2 : ℝ) ^ (1 / s) := Real.rpow_nonneg zero_le_two _
  have hfin : ENNReal.ofReal ((2 : ℝ) ^ (1 / s)) *
      (discreteOrliczMorreyENorm φ Φ x + discreteOrliczMorreyENorm φ Φ y) ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hx, hy⟩)).ne
  calc discreteOrliczMorreyNorm φ Φ (x + y)
      ≤ (ENNReal.ofReal ((2 : ℝ) ^ (1 / s)) *
          (discreteOrliczMorreyENorm φ Φ x + discreteOrliczMorreyENorm φ Φ y)).toReal :=
        ENNReal.toReal_mono hfin (discreteOrliczMorreyENorm_add_le hφ hΦ x y)
    _ = (2 : ℝ) ^ (1 / s) *
          (discreteOrliczMorreyNorm φ Φ x + discreteOrliczMorreyNorm φ Φ y) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0, ENNReal.toReal_add hx.ne hy.ne,
          discreteOrliczMorreyNorm_def, discreteOrliczMorreyNorm_def]

/-! ### Bundled Sequence Space `DiscreteOrliczMorreySpace` and Theorem 3.7 -/

/-- The generalized discrete Orlicz-Morrey sequence space `ℓ_{φ, Φ_s}` of real sequences
`x : ℤ → ℝ` with finite Orlicz-Morrey extended norm. -/
@[ext]
structure DiscreteOrliczMorreySpace (s : ℝ) (φ : ℕ → ℝ) (Φ : ℝ → ℝ) where
  /-- The underlying real-valued sequence on `ℤ`. -/
  toFun : ℤ → ℝ
  /-- Proof that the sequence belongs to `ℓ_{φ, Φ_s}`. -/
  mem' : MemDiscreteOrliczMorrey φ Φ toFun

namespace DiscreteOrliczMorreySpace

instance instFunLike (s : ℝ) (φ : ℕ → ℝ) (Φ : ℝ → ℝ) :
    FunLike (DiscreteOrliczMorreySpace s φ Φ) ℤ ℝ where
  coe x := x.toFun
  coe_injective x y h := by cases x; cases y; congr

@[simp]
theorem coe_mk {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ} (x : ℤ → ℝ)
    (hx : MemDiscreteOrliczMorrey φ Φ x) :
    ((⟨x, hx⟩ : DiscreteOrliczMorreySpace s φ Φ) : ℤ → ℝ) = x :=
  rfl

theorem mem_coe {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ} (x : DiscreteOrliczMorreySpace s φ Φ) :
    MemDiscreteOrliczMorrey φ Φ x :=
  x.mem'

/-- The generalized discrete Orlicz-Morrey quasi-norm `‖x‖_{ℓ_{φ, Φ_s}}`. -/
noncomputable instance instNorm (s : ℝ) (φ : ℕ → ℝ) (Φ : ℝ → ℝ) :
    Norm (DiscreteOrliczMorreySpace s φ Φ) where
  norm x := discreteOrliczMorreyNorm φ Φ x

theorem norm_def {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ} (x : DiscreteOrliczMorreySpace s φ Φ) :
    ‖x‖ = discreteOrliczMorreyNorm φ Φ x :=
  rfl

section VectorSpace

section Instances

variable (s : ℝ) (φ : ℕ → ℝ) (Φ : ℝ → ℝ) [hφ : Fact (IsMorreyWeight φ)]
  [hΦ : Fact (IsSYoungFunction s Φ)]

instance instZero : Zero (DiscreteOrliczMorreySpace s φ Φ) :=
  ⟨⟨0, memDiscreteOrliczMorrey_zero hφ.out hΦ.out⟩⟩

instance instAdd : Add (DiscreteOrliczMorreySpace s φ Φ) :=
  ⟨fun x y ↦ ⟨x + y, x.mem'.add hφ.out hΦ.out y.mem'⟩⟩

omit hφ in
instance instNeg : Neg (DiscreteOrliczMorreySpace s φ Φ) :=
  ⟨fun x ↦ ⟨-x, x.mem'.neg hΦ.out⟩⟩

instance instSub : Sub (DiscreteOrliczMorreySpace s φ Φ) :=
  ⟨fun x y ↦ ⟨x - y, x.mem'.sub hφ.out hΦ.out y.mem'⟩⟩

omit hφ in
instance instSMul : SMul ℝ (DiscreteOrliczMorreySpace s φ Φ) :=
  ⟨fun a x ↦ ⟨a • (x : ℤ → ℝ), x.mem'.smul hΦ.out a⟩⟩

instance instAddCommGroup : AddCommGroup (DiscreteOrliczMorreySpace s φ Φ) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by ext k; exact add_assoc _ _ _
  zero_add _ := by ext k; exact zero_add _
  add_zero _ := by ext k; exact add_zero _
  neg_add_cancel _ := by ext k; exact neg_add_cancel _
  add_comm _ _ := by ext k; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext k; exact sub_eq_add_neg _ _

instance instModule : Module ℝ (DiscreteOrliczMorreySpace s φ Φ) where
  one_smul _ := by ext k; exact one_mul _
  mul_smul _ _ _ := by ext k; exact mul_assoc _ _ _
  smul_zero _ := by ext k; exact mul_zero _
  smul_add _ _ _ := by ext k; exact mul_add _ _ _
  add_smul _ _ _ := by ext k; exact add_mul _ _ _
  zero_smul _ := by ext k; exact zero_mul _

@[simp]
theorem coe_zero : ((0 : DiscreteOrliczMorreySpace s φ Φ) : ℤ → ℝ) = 0 :=
  rfl

@[simp]
theorem coe_add (x y : DiscreteOrliczMorreySpace s φ Φ) :
    ((x + y : DiscreteOrliczMorreySpace s φ Φ) : ℤ → ℝ) = x + y :=
  rfl

omit hφ in
@[simp]
theorem coe_neg (x : DiscreteOrliczMorreySpace s φ Φ) :
    ((-x : DiscreteOrliczMorreySpace s φ Φ) : ℤ → ℝ) = -x :=
  rfl

@[simp]
theorem coe_sub (x y : DiscreteOrliczMorreySpace s φ Φ) :
    ((x - y : DiscreteOrliczMorreySpace s φ Φ) : ℤ → ℝ) = x - y :=
  rfl

omit hφ in
@[simp]
theorem coe_smul (a : ℝ) (x : DiscreteOrliczMorreySpace s φ Φ) :
    ((a • x : DiscreteOrliczMorreySpace s φ Φ) : ℤ → ℝ) = a • (x : ℤ → ℝ) :=
  rfl

end Instances

/-- **Theorem 3.7**: `(DiscreteOrliczMorreySpace s φ Φ, ‖·‖)` is a `2 ^ (1 / s)`-quasi-normed
vector space over `ℝ`. -/
theorem isQuasiNorm (s : ℝ) (φ : ℕ → ℝ) (Φ : ℝ → ℝ)
    [hφ : Fact (IsMorreyWeight φ)] [hΦ : Fact (IsSYoungFunction s Φ)] :
    NormedSpace.IsQuasiNorm ℝ (DiscreteOrliczMorreySpace s φ Φ) ((2 : ℝ) ^ (1 / s)) := by
  refine ⟨Real.one_le_rpow one_le_two (one_div_nonneg.2 hΦ.out.s_pos.le),
    fun x ↦ discreteOrliczMorreyNorm_nonneg φ Φ x, fun x ↦ ?_, fun a x ↦ ?_, fun x y ↦ ?_⟩
  · change discreteOrliczMorreyNorm φ Φ (x : ℤ → ℝ) = 0 ↔ x = 0
    rw [discreteOrliczMorreyNorm_eq_zero_iff hφ.out hΦ.out x.mem_coe]
    exact ⟨fun h ↦ DFunLike.coe_injective h, fun h ↦ by rw [h, coe_zero]⟩
  · change discreteOrliczMorreyNorm φ Φ ((a • x : DiscreteOrliczMorreySpace s φ Φ) : ℤ → ℝ) =
      ‖a‖ * discreteOrliczMorreyNorm φ Φ (x : ℤ → ℝ)
    rw [coe_smul, discreteOrliczMorreyNorm_smul hΦ.out, Real.norm_eq_abs]
  · exact discreteOrliczMorreyNorm_add_le hφ.out hΦ.out x.mem' y.mem'

/-- Non-triviality witness: the Kronecker delta `Pi.single 0 1` belongs to
`DiscreteOrliczMorreySpace s φ Φ` for every `IsMorreyWeight φ` and `IsSYoungFunction s Φ`. -/
theorem mem_single_zero {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) :
    MemDiscreteOrliczMorrey φ Φ (Pi.single (M := fun _ : ℤ ↦ ℝ) 0 1) := by
  set u : ℝ := sYoungInv Φ (1 / φ 1)
  have hu_nn : 0 ≤ u := hΦ.sYoungInv_nonneg _
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hΦu : Φ u = 1 / φ 1 := hΦ.apply_sYoungInv (div_nonneg zero_le_one (hφ.nonneg 0))
    rw [hu0, hΦ.map_zero] at hΦu
    exact (div_pos zero_lt_one (hφ.pos 0)).ne hΦu
  have hu_pos : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm hu_ne)
  set B : ℝ := max 1 (1 / u + 1)
  have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hle_B : discreteOrliczMorreyENorm φ Φ (Pi.single (M := fun _ : ℤ ↦ ℝ) 0 1) ≤
      ENNReal.ofReal B := by
    refine iSup₂_le fun m N ↦ ENNReal.ofReal_le_ofReal ?_
    refine localOrliczMorreyNorm_le_of_sum_le_one φ Φ _ m N hB_pos ?_
    rw [localOrliczMorreySum_def, card_discreteSymmInterval]
    have hsum_le :
        ∑ k ∈ discreteSymmInterval m N,
          Φ (|(Pi.single (M := fun _ : ℤ ↦ ℝ) 0 1) k| / B) ≤ Φ (1 / B) := by
      by_cases h0 : (0 : ℤ) ∈ discreteSymmInterval m N
      · rw [Finset.sum_eq_single 0
          (fun k _ hk0 ↦ by simp [Pi.single_eq_of_ne hk0, hΦ.map_zero])
          (fun h ↦ absurd h0 h)]
        simp
      · rw [Finset.sum_eq_zero fun k hk ↦ by
          have hk0 : k ≠ 0 := fun h ↦ h0 (h ▸ hk)
          simp [Pi.single_eq_of_ne hk0, hΦ.map_zero]]
        exact hΦ.nonneg (div_nonneg zero_le_one hB_pos.le)
    have hdiv_le : 1 / B ≤ u := by
      have hgt : 1 / u < B := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      rw [one_div] at hgt ⊢
      exact (inv_le_comm₀ hu_pos hB_pos).1 hgt.le
    have hΦ_le : Φ (1 / B) ≤ 1 / φ 1 := by
      calc Φ (1 / B) ≤ Φ u := hΦ.monotoneOn (div_nonneg zero_le_one hB_pos.le) hu_nn hdiv_le
        _ = 1 / φ 1 := hΦ.apply_sYoungInv (div_nonneg zero_le_one (hφ.nonneg 0))
    have hw_le : φ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ) ≤ φ 1 := by
      simpa using hφ.div_le_apply_one N
    calc (φ (2 * N + 1) / ((2 * N + 1 : ℕ) : ℝ)) *
          ∑ k ∈ discreteSymmInterval m N, Φ (|(Pi.single (M := fun _ : ℤ ↦ ℝ) 0 1) k| / B)
        ≤ φ 1 * (1 / φ 1) :=
          mul_le_mul hw_le (hsum_le.trans hΦ_le)
            (Finset.sum_nonneg fun _ _ ↦ hΦ.nonneg (div_nonneg (abs_nonneg _) hB_pos.le))
            (hφ.nonneg 0)
      _ = 1 := mul_one_div_cancel (hφ.pos 0).ne'
  exact hle_B.trans_lt ENNReal.ofReal_lt_top

instance instNontrivial (s : ℝ) (φ : ℕ → ℝ) (Φ : ℝ → ℝ) [hφ : Fact (IsMorreyWeight φ)]
    [hΦ : Fact (IsSYoungFunction s Φ)] : Nontrivial (DiscreteOrliczMorreySpace s φ Φ) := by
  refine ⟨⟨Pi.single (M := fun _ : ℤ ↦ ℝ) 0 1, mem_single_zero hφ.out hΦ.out⟩, 0, fun h ↦ ?_⟩
  have h0 : (Pi.single (M := fun _ : ℤ ↦ ℝ) 0 1 0) = 0 := by
    simpa only [coe_mk, coe_zero, Pi.zero_apply] using
      congrArg (fun f : DiscreteOrliczMorreySpace s φ Φ ↦ f 0) h
  simp at h0

end VectorSpace

end DiscreteOrliczMorreySpace

end Papers.arxiv_2511_04004
