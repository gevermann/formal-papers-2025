module

public import Papers.arxiv_2509_07503.InformationPackets
public import Papers.arxiv_2509_07503.GaborCriterion
public import Papers.arxiv_2509_07503.GaborDensity

/-!
# Gabor Weaving of Information Packets and Density Obstruction

Formalization of Gabor weaving results from Section 3 of Christensen, Kim, and Kim
(`arXiv:2509.07503`):
1. Gabor modulation subspaces
   $V_n := \overline{\mathrm{span}}\{E_{mb} T_{na} g\}_{m \in \mathbb{Z}}$,
   commutator relation $T_{\ell a} E_{mb} = e^{-2\pi i m b \ell a} E_{mb} T_{\ell a}$,
   irregular-shift Gabor frames, and $N$-woven Gabor information packets
   (`\{V_{Nn+\ell}\}_{n \in \mathbb{Z}}`), with the sharp
   lower-bound support interval $[0, a(2N - 1)]$ and a compiling counterexample for $[0, aN]$ when
   $N \ge 2$.
2. Non-existence of a single Gabor frame splitting simultaneously into $N$ woven sub-lattice
   frames for all $N \ge 1$ (Remark 3.6(i)), contrasting with the wavelet case.
3. Modulation-partition Gabor weaving via the unitary Fourier transform on $L^2(\mathbb{R},
   \mathbb{C})$ (Remark 3.6(ii)).

## Main declarations

- Gabor modulation subspaces & commutator: `gaborModulationSubspace`,
  `gaborModulationSubspace_def`, `toSubmodule_gaborModulationSubspace`,
  `mem_gaborModulationSubspace_iff`, `timeFreqShiftLp_mem_gaborModulationSubspace`,
  `gaborModulationSubspace_eq_closure_span_gaborSystemLp`, `translateLp_timeFreqShiftLp_comm`.
- Sub-lattice and irregular-shift Gabor frames & weaving (Example 3.5):
  `isHilbertFrame_gaborSystemLp_shift_residue`,
  `isInformationPacket_gaborModulationSubspace_arithProg`,
  `isHilbertFrame_irregGaborSystemLp_mod_shift`,
  `areWovenInformationPackets_gaborModulationSubspace`,
  `gaborRectWindowLp`, `areWovenInformationPackets_gaborRectWindowLp`.
- Counterexample for `[0, a * N]` when `N = 2` (Example 3.5):
  `counterexample_example_3_5_lower_bound`, `counterexample_example_3_5_not_frame`.
- Density obstruction for universal-`N` Gabor splitting (Remark 3.6(i)):
  `not_forall_pos_isGaborFrameLp_sublattice`, `not_forall_pos_isGaborFrame_sublattice`.
- Modulation-partition Gabor weaving via Fourier transform (Remark 3.6(ii)):
  `gaborTranslationSubspace`, `gaborTranslationSubspace_def`,
  `mapEquiv_fourierTransform_gaborTranslationSubspace`,
  `areWovenInformationPackets_gaborTranslationSubspace`.

## Source correspondence

From `2025Wavelets-arXive-Version.tex` (`arXiv:2509.07503v1`,
Section 3 `\label{251901s}`):
- `\label{252001a}` (Equation (3.6), line 976): `gaborModulationSubspace`.
- `\label{252001b}`, `\label{251901pa}` (Example 3.5, lines 956–999):
  `translateLp_timeFreqShiftLp_comm`, `isHilbertFrame_gaborSystemLp_shift_residue`,
  `isInformationPacket_gaborModulationSubspace_arithProg`,
  `isHilbertFrame_irregGaborSystemLp_mod_shift`,
  `areWovenInformationPackets_gaborModulationSubspace`,
  `areWovenInformationPackets_gaborRectWindowLp`,
  `counterexample_example_3_5_lower_bound`, `counterexample_example_3_5_not_frame`.
- Remark 3.6(i) (lines 1004–1009): `not_forall_pos_isGaborFrameLp_sublattice`,
  `not_forall_pos_isGaborFrame_sublattice`.
- Remark 3.6(ii) (lines 1010–1013): `gaborTranslationSubspace`,
  `mapEquiv_fourierTransform_gaborTranslationSubspace`,
  `areWovenInformationPackets_gaborTranslationSubspace`.

## Formalization Notes

In Example 3.5 (`\label{252001b}`, lines 964–988), requiring $|g(x)| \ge \epsilon > 0$ only on
$[0, aN]$ suffices for each individual arithmetic progression $\{V_{Nn+\ell}\}_{n \in \mathbb{Z}}$,
but for $N \ge 2$ and arbitrary choices $\ell_n \in \{0, \dots, N-1\}$ the consecutive shifts
$\gamma_n = nNa + \ell_n a$ can have step $\gamma_{n+1} - \gamma_n = a(2N - 1) > aN$, leaving a gap
on which $\sum_{n \in \mathbb{Z}} |g(x - \gamma_n)|^2 = 0$ (see
`counterexample_example_3_5_lower_bound` and `counterexample_example_3_5_not_frame`). Requiring
$|g(x)| \ge \epsilon > 0$ on $[0, a(2N - 1)]$ repairs the lower frame bound and weaving conclusion
(`isHilbertFrame_irregGaborSystemLp_mod_shift`,
`areWovenInformationPackets_gaborModulationSubspace`).
-/

namespace Papers.arxiv_2509_07503

public section
noncomputable section

open MeasureTheory Set Filter Topology Gabor InnerProductSpace ClosedSubmodule
open scoped ENNReal NNReal FourierTransform InnerProductSpace ComplexConjugate

/-! ### Gabor modulation subspaces and translation-modulation commutator -/

/-- The closed Gabor modulation subspace
`V_n = closure (span {E_{m b} T_{n a} g | m ∈ ℤ})` in `L²(ℝ, ℂ)`. -/
def gaborModulationSubspace (g : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (n : ℤ) :
    ClosedSubmodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (Submodule.span ℂ (Set.range fun m : ℤ ↦
    timeFreqShiftLp (a * (n : ℝ)) (b * (m : ℝ)) g)).closure

/-- Definitional equation for `gaborModulationSubspace`. -/
theorem gaborModulationSubspace_def (g : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (n : ℤ) :
    gaborModulationSubspace g a b n =
      (Submodule.span ℂ (Set.range fun m : ℤ ↦
        timeFreqShiftLp (a * (n : ℝ)) (b * (m : ℝ)) g)).closure := by rfl

/-- Underlying submodule of `gaborModulationSubspace g a b n`. -/
theorem toSubmodule_gaborModulationSubspace (g : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (n : ℤ) :
    (gaborModulationSubspace g a b n).toSubmodule =
      (Submodule.span ℂ (Set.range fun m : ℤ ↦
        timeFreqShiftLp (a * (n : ℝ)) (b * (m : ℝ)) g)).topologicalClosure := by rfl

/-- Membership characterization for `gaborModulationSubspace g a b n`. -/
theorem mem_gaborModulationSubspace_iff (g : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (n : ℤ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ gaborModulationSubspace g a b n ↔
      f ∈ (Submodule.span ℂ (Set.range fun m : ℤ ↦
        timeFreqShiftLp (a * (n : ℝ)) (b * (m : ℝ)) g)).topologicalClosure := by rfl

/-- Every time-frequency atom `E_{m b} T_{n a} g` lies in `gaborModulationSubspace g a b n`. -/
theorem timeFreqShiftLp_mem_gaborModulationSubspace (g : Lp ℂ 2 (volume : Measure ℝ))
    (a b : ℝ) (n m : ℤ) :
    timeFreqShiftLp (a * (n : ℝ)) (b * (m : ℝ)) g ∈ gaborModulationSubspace g a b n :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m, rfl⟩)

/-- Expresses `gaborModulationSubspace g a b n` as the closed linear span of the `n`-th fiber of
`gaborSystemLp g a b`. -/
theorem gaborModulationSubspace_eq_closure_span_gaborSystemLp (g : Lp ℂ 2 (volume : Measure ℝ))
    (a b : ℝ) (n : ℤ) :
    gaborModulationSubspace g a b n =
      (Submodule.span ℂ (Set.range fun m : ℤ ↦ gaborSystemLp g a b (n, m))).closure := by
  simp_rw [gaborSystemLp_apply]
  rfl

/-- Translation-modulation commutator on `L²(ℝ, ℂ)`:
`T_{x₀} (E_ω T_y f) = exp (-2π i x₀ ω) • E_ω T_{x₀ + y} f`. -/
theorem translateLp_timeFreqShiftLp_comm (x₀ y ω : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    translateLp x₀ (timeFreqShiftLp y ω f) =
      Complex.exp (-2 * Real.pi * Complex.I * (x₀ : ℂ) * (ω : ℂ)) •
        timeFreqShiftLp (x₀ + y) ω f := by
  simp only [timeFreqShiftLp_apply]
  rw [translateLp_modulateLp_comm x₀ ω (translateLp y f), timeFreqShiftLp_apply,
    ← translateLp_add x₀ y]

/-! ### Private lattice covering and diagonal bound helpers for Example 3.5 -/

private lemma exists_arithProg_residue_mem_Ico {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N)
    (ℓ : Fin N) (x : ℝ) :
    ∃ n : ℤ, x - a * ((N : ℤ) * n + (ℓ.1 : ℤ)) ∈ Set.Ico (0 : ℝ) (a * (N : ℝ)) := by
  have haN : 0 < a * (N : ℝ) := mul_pos ha (Nat.cast_pos.mpr hN)
  let y : ℝ := x - a * (ℓ.1 : ℝ)
  let n : ℤ := ⌊y / (a * (N : ℝ))⌋
  refine ⟨n, ?_⟩
  have h1 : (n : ℝ) * (a * (N : ℝ)) ≤ y := (le_div_iff₀ haN).mp (Int.floor_le _)
  have h2 : y < ((n : ℝ) + 1) * (a * (N : ℝ)) :=
    (div_lt_iff₀ haN).mp (Int.lt_floor_add_one _)
  have heq : x - a * ((N : ℤ) * n + (ℓ.1 : ℤ)) = y - (n : ℝ) * (a * (N : ℝ)) := by
    dsimp only [y]; push_cast; ring
  rw [heq]
  exact ⟨by linarith, by linarith⟩

private lemma exists_irreg_shift_mem_Icc {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N)
    (ℓ : ℤ → Fin N) (x : ℝ) :
    ∃ n : ℤ, x - a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)) ∈
      Set.Icc (0 : ℝ) (a * (2 * (N : ℝ) - 1)) := by
  have haN : 0 < a * (N : ℝ) := mul_pos ha (Nat.cast_pos.mpr hN)
  let y : ℝ := x - a * ((N : ℝ) - 1)
  let n : ℤ := ⌊y / (a * (N : ℝ))⌋
  refine ⟨n, ?_⟩
  have h1 : (n : ℝ) * (a * (N : ℝ)) ≤ y := (le_div_iff₀ haN).mp (Int.floor_le _)
  have h2 : y < ((n : ℝ) + 1) * (a * (N : ℝ)) :=
    (div_lt_iff₀ haN).mp (Int.lt_floor_add_one _)
  have hℓ_nonneg : (0 : ℝ) ≤ ((ℓ n).1 : ℝ) := Nat.cast_nonneg _
  have hℓ_le : ((ℓ n).1 : ℝ) ≤ (N : ℝ) - 1 := by
    have hlt : (ℓ n).1 < N := (ℓ n).2
    have hle : ((ℓ n).1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hlt
    linarith
  have heq : x - a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)) =
      (y - (n : ℝ) * (a * (N : ℝ))) + a * (((N : ℝ) - 1) - ((ℓ n).1 : ℝ)) := by
    dsimp only [y]; push_cast; ring
  rw [heq]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma diag_sum_upper_of_support_Icc {g : ℝ → ℂ} {u v : ℝ}
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc u v → g x = 0) {M : ℝ}
    (hbd : ∀ᵐ x ∂volume, ‖g x‖ ≤ M) {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N)
    (ℓ : ℤ → Fin N) :
    let K : ℕ := ⌈(v - u) / (a * (N : ℝ))⌉₊ + 3
    ∀ᵐ x ∂volume, Summable (fun n : ℤ ↦ ‖g (x - a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)))‖ ^ 2) ∧
      (∑' n : ℤ, ‖g (x - a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)))‖ ^ 2) ≤ (K : ℝ) * M ^ 2 := by
  intro K
  have haN : 0 < a * (N : ℝ) := mul_pos ha (Nat.cast_pos.mpr hN)
  have hshift_bd : ∀ n : ℤ, ∀ᵐ x ∂volume, ‖g (x - a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)))‖ ≤ M :=
    fun n ↦ (measurePreserving_sub_right volume
      (a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)))).quasiMeasurePreserving.ae hbd
  filter_upwards [ae_all_iff.mpr hshift_bd] with x hx
  let n₀ : ℤ := ⌊(x - v) / (a * (N : ℝ))⌋
  let n₁ : ℤ := n₀ + ((⌈(v - u) / (a * (N : ℝ))⌉₊ + 2 : ℕ) : ℤ)
  let S : Finset ℤ := Finset.Icc n₀ n₁
  have hvanish : ∀ n ∉ S, ‖g (x - a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)))‖ ^ 2 = 0 := by
    intro n hn
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    have hnot : x - a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)) ∉ Set.Icc u v := by
      rcases hn with hlt | hgt
      · have hn_le : (n : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n₀)
        have hfl : (n₀ : ℝ) * (a * (N : ℝ)) ≤ x - v := (le_div_iff₀ haN).mp (Int.floor_le _)
        have hℓ_lt : ((ℓ n).1 : ℝ) < (N : ℝ) := by exact_mod_cast (ℓ n).2
        have hshift_lt : a * ((N : ℝ) * (n : ℝ) + ((ℓ n).1 : ℝ)) < (n₀ : ℝ) * (a * (N : ℝ)) := by
          have h1 : (N : ℝ) * (n : ℝ) + ((ℓ n).1 : ℝ) < (N : ℝ) * (n₀ : ℝ) := by
            have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            nlinarith
          calc a * ((N : ℝ) * (n : ℝ) + ((ℓ n).1 : ℝ))
              < a * ((N : ℝ) * (n₀ : ℝ)) := mul_lt_mul_of_pos_left h1 ha
            _ = (n₀ : ℝ) * (a * (N : ℝ)) := by ring
        intro hmem
        have hv : x - a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)) ≤ v := hmem.2
        push_cast at hv
        have hlt_xv : a * ((N : ℝ) * (n : ℝ) + ((ℓ n).1 : ℝ)) < x - v := hshift_lt.trans_le hfl
        linarith
      · have hn1_le : (n₁ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : n₁ + 1 ≤ n)
        have hceil : (v - u) / (a * (N : ℝ)) ≤ (⌈(v - u) / (a * (N : ℝ))⌉₊ : ℝ) :=
          Nat.le_ceil _
        have hvu_le : v - u ≤ (⌈(v - u) / (a * (N : ℝ))⌉₊ : ℝ) * (a * (N : ℝ)) :=
          (div_le_iff₀ haN).mp hceil
        have hfl_gt : x - v < ((n₀ : ℝ) + 1) * (a * (N : ℝ)) :=
          (div_lt_iff₀ haN).mp (Int.lt_floor_add_one _)
        have hℓ_nonneg : (0 : ℝ) ≤ ((ℓ n).1 : ℝ) := Nat.cast_nonneg _
        have hn₁_cast : (n₁ : ℝ) = (n₀ : ℝ) + (⌈(v - u) / (a * (N : ℝ))⌉₊ : ℝ) + 2 := by
          dsimp only [n₁]; push_cast; ring
        intro hmem
        have hu : u ≤ x - a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)) := hmem.1
        push_cast at hu
        nlinarith
    rw [hsupp _ hnot, norm_zero, zero_pow two_ne_zero]
  have hsum : Summable (fun n : ℤ ↦ ‖g (x - a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)))‖ ^ 2) :=
    summable_of_ne_finset_zero hvanish
  refine ⟨hsum, ?_⟩
  rw [tsum_eq_sum hvanish]
  have hcard : S.card = K := by
    dsimp only [S, n₁, K]
    rw [Int.card_Icc]
    omega
  calc ∑ n ∈ S, ‖g (x - a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)))‖ ^ 2
      ≤ ∑ _n ∈ S, M ^ 2 :=
        Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hx n) 2
    _ = ((S.card : ℕ) : ℝ) * M ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ = (K : ℝ) * M ^ 2 := by rw [hcard]

/-! ### Sub-lattice and irregular-shift Gabor frames and woven packets (Example 3.5) -/

/-- **Arithmetic-progression sub-lattice Gabor frame (Example 3.5)**: if `g : ℝ → ℂ` lies in
`L²(ℝ, ℂ)`, vanishes outside `[u, v]` (`u < v`), satisfies `‖g x‖ ≤ M` a.e. and `ε ≤ ‖g x‖` a.e.
on `[0, a * N]` (`a > 0`, `N > 0`, `ε > 0`), and `0 < b ≤ (v - u)⁻¹`, then for every residue
`ℓ : Fin N`, `{E_{m b} T_{(n N + ℓ) a} g}_{n, m ∈ ℤ}` is a Hilbert frame for `L²(ℝ, ℂ)`. -/
theorem isHilbertFrame_gaborSystemLp_shift_residue {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {u v : ℝ} (huv : u < v) (hsupp : ∀ x : ℝ, x ∉ Set.Icc u v → g x = 0)
    {M ε : ℝ} (hε : 0 < ε) (hbd : ∀ᵐ x ∂volume, ‖g x‖ ≤ M)
    {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N)
    (hlow : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) (a * (N : ℝ)) → ε ≤ ‖g x‖)
    {b : ℝ} (hb : b ∈ Set.Ioc 0 (v - u)⁻¹) (ℓ : Fin N) :
    ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
      (fun nm : ℤ × ℤ ↦
        timeFreqShiftLp (a * ((N : ℤ) * nm.1 + (ℓ.1 : ℤ))) (b * (nm.2 : ℝ)) (hg.toLp g)) A B := by
  let K : ℕ := ⌈(v - u) / (a * (N : ℝ))⌉₊ + 3
  have hA₀ : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hshift_low : ∀ n : ℤ, ∀ᵐ x ∂volume,
      x - a * ((N : ℤ) * n + (ℓ.1 : ℤ)) ∈ Set.Icc (0 : ℝ) (a * (N : ℝ)) →
        ε ≤ ‖g (x - a * ((N : ℤ) * n + (ℓ.1 : ℤ)))‖ := fun n ↦
    (measurePreserving_sub_right volume
      (a * ((N : ℤ) * n + (ℓ.1 : ℤ)))).quasiMeasurePreserving.ae hlow
  have hdiag : ∀ᵐ x ∂volume,
      Summable (fun n : ℤ ↦ ‖g (x - a * ((N : ℤ) * n + (ℓ.1 : ℤ)))‖ ^ 2) ∧
      ε ^ 2 ≤ (∑' n : ℤ, ‖g (x - a * ((N : ℤ) * n + (ℓ.1 : ℤ)))‖ ^ 2) ∧
      (∑' n : ℤ, ‖g (x - a * ((N : ℤ) * n + (ℓ.1 : ℤ)))‖ ^ 2) ≤ (K : ℝ) * M ^ 2 := by
    filter_upwards [diag_sum_upper_of_support_Icc hsupp hbd ha hN (fun _ ↦ ℓ),
      ae_all_iff.mpr hshift_low] with x hx hxl
    obtain ⟨n₀, hn₀⟩ := exists_arithProg_residue_mem_Ico ha hN ℓ x
    have hn₀_Icc : x - a * ((N : ℤ) * n₀ + (ℓ.1 : ℤ)) ∈ Set.Icc (0 : ℝ) (a * (N : ℝ)) :=
      ⟨hn₀.1, hn₀.2.le⟩
    have hle : ε ^ 2 ≤ ‖g (x - a * ((N : ℤ) * n₀ + (ℓ.1 : ℤ)))‖ ^ 2 :=
      pow_le_pow_left₀ hε.le (hxl n₀ hn₀_Icc) 2
    exact ⟨hx.1, hle.trans (hx.1.le_tsum n₀ fun _ _ ↦ sq_nonneg _), hx.2⟩
  refine ⟨ε ^ 2 / b, max (ε ^ 2) ((K : ℝ) * M ^ 2) / b, ?_⟩
  have hf := isHilbertFrame_irregGaborSystemLp_of_support_Icc hg huv hsupp hb
    (fun n : ℤ ↦ a * ((N : ℤ) * n + (ℓ.1 : ℤ))) hA₀ (le_max_left _ _)
    (hdiag.mono fun _ hx ↦ ⟨hx.1, hx.2.1, hx.2.2.trans (le_max_right _ _)⟩)
  rwa [irregGaborSystemLp_def] at hf

/-- **Arithmetic-progression Gabor information packet**: each individual
residue class `n ↦ gaborModulationSubspace (hg.toLp g) a b ((N : ℤ) * n + (ℓ.1 : ℤ))` (`ℓ : Fin N`)
is an information packet in `L²(ℝ, ℂ)`. -/
theorem isInformationPacket_gaborModulationSubspace_arithProg {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {u v : ℝ} (huv : u < v) (hsupp : ∀ x : ℝ, x ∉ Set.Icc u v → g x = 0)
    {M ε : ℝ} (hε : 0 < ε) (hbd : ∀ᵐ x ∂volume, ‖g x‖ ≤ M)
    {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N)
    (hlow : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) (a * (N : ℝ)) → ε ≤ ‖g x‖)
    {b : ℝ} (hb : b ∈ Set.Ioc 0 (v - u)⁻¹) (ℓ : Fin N) :
    IsInformationPacket
      (fun n : ℤ ↦ gaborModulationSubspace (hg.toLp g) a b ((N : ℤ) * n + (ℓ.1 : ℤ))) := by
  obtain ⟨_, _, hf⟩ :=
    isHilbertFrame_gaborSystemLp_shift_residue hg huv hsupp hε hbd ha hN hlow hb ℓ
  have hinfo := isInformationPacket_closure_span_fiber_of_isHilbertFrame hf
  have heq : (fun j : ℤ ↦
      (Submodule.span ℂ (Set.range fun k : ℤ ↦
        timeFreqShiftLp (a * ((N : ℤ) * j + (ℓ.1 : ℤ))) (b * (k : ℝ)) (hg.toLp g))).closure) =
      fun n : ℤ ↦ gaborModulationSubspace (hg.toLp g) a b ((N : ℤ) * n + (ℓ.1 : ℤ)) := by
    funext n
    rw [gaborModulationSubspace_def]
    congr 2; ext u
    simp only [Set.mem_range]; push_cast; rfl
  rwa [heq] at hinfo

/-- **Irregular-shift Gabor frame theorem (repaired Example 3.5)**: if
`g : ℝ → ℂ` lies in `L²(ℝ, ℂ)`, vanishes outside `[u, v]` (`u < v`), satisfies `‖g x‖ ≤ M` a.e.
and `ε ≤ ‖g x‖` a.e. on `[0, a * (2 * N - 1)]` (`a > 0`, `N > 0`, `ε > 0`), and
`0 < b ≤ (v - u)⁻¹`, then for every choice `ℓ : ℤ → Fin N`,
`{E_{m b} T_{(n N + ℓ n) a} g}_{n, m ∈ ℤ}` is a Hilbert frame for `L²(ℝ, ℂ)`. -/
theorem isHilbertFrame_irregGaborSystemLp_mod_shift {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {u v : ℝ} (huv : u < v) (hsupp : ∀ x : ℝ, x ∉ Set.Icc u v → g x = 0)
    {M ε : ℝ} (hε : 0 < ε) (hbd : ∀ᵐ x ∂volume, ‖g x‖ ≤ M)
    {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N)
    (hlow : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) (a * (2 * (N : ℝ) - 1)) → ε ≤ ‖g x‖)
    {b : ℝ} (hb : b ∈ Set.Ioc 0 (v - u)⁻¹) (ℓ : ℤ → Fin N) :
    ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
      (irregGaborSystemLp (hg.toLp g) (fun n : ℤ ↦ a * ((N : ℤ) * n + ((ℓ n).1 : ℤ))) b) A B := by
  let K : ℕ := ⌈(v - u) / (a * (N : ℝ))⌉₊ + 3
  have hA₀ : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hshift_low : ∀ n : ℤ, ∀ᵐ x ∂volume,
      x - a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)) ∈ Set.Icc (0 : ℝ) (a * (2 * (N : ℝ) - 1)) →
        ε ≤ ‖g (x - a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)))‖ := fun n ↦
    (measurePreserving_sub_right volume
      (a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)))).quasiMeasurePreserving.ae hlow
  have hdiag : ∀ᵐ x ∂volume,
      Summable (fun n : ℤ ↦ ‖g (x - a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)))‖ ^ 2) ∧
      ε ^ 2 ≤ (∑' n : ℤ, ‖g (x - a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)))‖ ^ 2) ∧
      (∑' n : ℤ, ‖g (x - a * ((N : ℤ) * n + ((ℓ n).1 : ℤ)))‖ ^ 2) ≤ (K : ℝ) * M ^ 2 := by
    filter_upwards [diag_sum_upper_of_support_Icc hsupp hbd ha hN ℓ,
      ae_all_iff.mpr hshift_low] with x hx hxl
    obtain ⟨n₀, hn₀⟩ := exists_irreg_shift_mem_Icc ha hN ℓ x
    have hle : ε ^ 2 ≤ ‖g (x - a * ((N : ℤ) * n₀ + ((ℓ n₀).1 : ℤ)))‖ ^ 2 :=
      pow_le_pow_left₀ hε.le (hxl n₀ hn₀) 2
    exact ⟨hx.1, hle.trans (hx.1.le_tsum n₀ fun _ _ ↦ sq_nonneg _), hx.2⟩
  refine ⟨ε ^ 2 / b, max (ε ^ 2) ((K : ℝ) * M ^ 2) / b, ?_⟩
  exact isHilbertFrame_irregGaborSystemLp_of_support_Icc hg huv hsupp hb
    (fun n : ℤ ↦ a * ((N : ℤ) * n + ((ℓ n).1 : ℤ))) hA₀ (le_max_left _ _)
    (hdiag.mono fun _ hx ↦ ⟨hx.1, hx.2.1, hx.2.2.trans (le_max_right _ _)⟩)

/-- **Woven Gabor information packets (repaired Example 3.5)**: under the
compact-support and lower-bound hypotheses on `[0, a * (2 * N - 1)]`, the `N` collections
`ℓ ↦ (n ↦ gaborModulationSubspace (hg.toLp g) a b ((N : ℤ) * n + (ℓ.1 : ℤ)))` form woven
information packets in `L²(ℝ, ℂ)`. -/
theorem areWovenInformationPackets_gaborModulationSubspace {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {u v : ℝ} (huv : u < v) (hsupp : ∀ x : ℝ, x ∉ Set.Icc u v → g x = 0)
    {M ε : ℝ} (hε : 0 < ε) (hbd : ∀ᵐ x ∂volume, ‖g x‖ ≤ M)
    {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N)
    (hlow : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) (a * (2 * (N : ℝ) - 1)) → ε ≤ ‖g x‖)
    {b : ℝ} (hb : b ∈ Set.Ioc 0 (v - u)⁻¹) :
    AreWovenInformationPackets
      (fun (ℓ : Fin N) (n : ℤ) ↦
        gaborModulationSubspace (hg.toLp g) a b ((N : ℤ) * n + (ℓ.1 : ℤ))) := by
  refine areWovenInformationPackets_iff_forall_choice.mpr fun ℓ ↦ ?_
  obtain ⟨_, _, hf⟩ :=
    isHilbertFrame_irregGaborSystemLp_mod_shift hg huv hsupp hε hbd ha hN hlow hb ℓ
  have hinfo := isInformationPacket_closure_span_fiber_of_isHilbertFrame hf
  have heq : (fun j : ℤ ↦
      (Submodule.span ℂ (Set.range fun k : ℤ ↦
        irregGaborSystemLp (hg.toLp g)
          (fun n : ℤ ↦ a * ((N : ℤ) * n + ((ℓ n).1 : ℤ))) b (j, k))).closure) =
      fun n : ℤ ↦ gaborModulationSubspace (hg.toLp g) a b ((N : ℤ) * n + ((ℓ n).1 : ℤ)) := by
    funext n
    rw [gaborModulationSubspace_def]
    congr 2; ext u
    simp only [Set.mem_range, irregGaborSystemLp_apply]; push_cast; rfl
  rwa [heq] at hinfo

/-! ### Intended-domain positive witness for Example 3.5 -/

/-- Rectangular window `1_{[0, a * (2 * N - 1)]}` in `L²(ℝ, ℂ)` witnessing joint satisfiability of
the Gabor weaving hypotheses for all `a > 0`, `N > 0`, and `b ∈ (0, (a * (2 * N - 1))⁻¹]`. -/
def gaborRectWindowLp (a : ℝ) (N : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 measurableSet_Icc
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (1 : ℂ)
    (s := Set.Icc 0 (a * (2 * N - 1)))

/-- **Intended-domain joint non-vacuity witness** for Gabor weaving: for every `a > 0`, `N > 0`,
and `0 < b ≤ (a * (2 * N - 1))⁻¹`, `gaborRectWindowLp a N` induces `N` woven Gabor information
packets in `L²(ℝ, ℂ)`. -/
theorem areWovenInformationPackets_gaborRectWindowLp {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N)
    {b : ℝ} (hb : b ∈ Set.Ioc 0 (a * (2 * (N : ℝ) - 1))⁻¹) :
    AreWovenInformationPackets
      (fun (ℓ : Fin N) (n : ℤ) ↦
        gaborModulationSubspace (gaborRectWindowLp a N) a b ((N : ℤ) * n + (ℓ.1 : ℤ))) := by
  let I : Set ℝ := Set.Icc (0 : ℝ) (a * (2 * (N : ℝ) - 1))
  let g : ℝ → ℂ := I.indicator (fun _ ↦ (1 : ℂ))
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have huv : (0 : ℝ) < a * (2 * (N : ℝ) - 1) := mul_pos ha (by linarith)
  have hg_mem : MemLp g 2 volume := by
    have hfin : IsFiniteMeasure (volume.restrict I) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
      (MemLp.of_bound aestronglyMeasurable_const 1 (.of_forall fun _ ↦ by simp))
  have hg_eq : hg_mem.toLp g = gaborRectWindowLp a N := by
    apply Lp.ext
    exact hg_mem.coeFn_toLp.trans indicatorConstLp_coeFn.symm
  have hb' : b ∈ Set.Ioc 0 (a * (2 * (N : ℝ) - 1) - 0)⁻¹ := by
    simpa only [sub_zero] using hb
  rw [← hg_eq]
  refine areWovenInformationPackets_gaborModulationSubspace (M := 1) hg_mem huv
    (fun x hx ↦ Set.indicator_of_notMem hx _) one_pos
    (.of_forall fun x ↦ ?_) ha hN (.of_forall fun x hx ↦ ?_) hb'
  · dsimp only [g]
    by_cases hx : x ∈ I
    · rw [Set.indicator_of_mem hx, norm_one]
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact zero_le_one
  · dsimp only [g]
    rw [Set.indicator_of_mem hx, norm_one]

/-! ### Counterexample to `[0, a * N]` lower-bound sufficiency in Example 3.5 when `N = 2` -/

private lemma counterexample_notMem_Icc {x : ℝ} (hx : x ∈ Set.Ioo (2 : ℝ) 3) (n : ℤ) :
    let ℓ : ℤ → Fin 2 := fun k ↦ if k ≤ 0 then 0 else 1
    x - 1 * ((2 : ℤ) * n + ((ℓ n).1 : ℤ)) ∉ Set.Icc (0 : ℝ) 2 := by
  intro ℓ hmem
  by_cases hn : n ≤ 0
  · have hn_real : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hn
    have hℓ0 : ((ℓ n).1 : ℝ) = 0 := by simp [ℓ, hn]
    have h2 : x - 1 * ((2 : ℤ) * n + ((ℓ n).1 : ℤ)) ≤ 2 := hmem.2
    push_cast at h2
    linarith [hx.1]
  · have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hℓ1 : ((ℓ n).1 : ℝ) = 1 := by simp [ℓ, hn]
    have h1 : 0 ≤ x - 1 * ((2 : ℤ) * n + ((ℓ n).1 : ℤ)) := hmem.1
    push_cast at h1
    linarith [hx.2]

/-- Counterexample to the `[0, a * N]` lower-bound claim in Example 3.5 (`N = 2`, `a = 1`,
`b = 1 / 2`): for `g = 1_{[0, 2]}` and `ℓ n = if n ≤ 0 then 0 else 1`, every standing hypothesis
of Example 3.5 holds (`|g(x)| ≥ 1` on `[0, 2]`, `supp(g) ⊆ [0, 2]`, `0 < b ≤ 1 / 2`), yet
`∑' n : ℤ, ‖g (x - (2 * n + ℓ n))‖ ^ 2 = 0` for all `x ∈ (2, 3)`. -/
theorem counterexample_example_3_5_lower_bound :
    let g : ℝ → ℂ := (Set.Icc (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℂ))
    let ℓ : ℤ → Fin 2 := fun n ↦ if n ≤ 0 then 0 else 1
    MemLp g 2 volume ∧
    (∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 2 → g x = 0) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) (1 * (2 : ℕ)), 1 ≤ ‖g x‖) ∧
    (∀ x ∈ Set.Ioo (2 : ℝ) 3,
      (∑' n : ℤ, ‖g (x - 1 * ((2 : ℤ) * n + ((ℓ n).1 : ℤ)))‖ ^ 2) = 0) := by
  intro g ℓ
  have hg_mem : MemLp g 2 volume := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 2)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
      (MemLp.of_bound aestronglyMeasurable_const 1 (.of_forall fun _ ↦ by simp))
  refine ⟨hg_mem, fun x hx ↦ Set.indicator_of_notMem hx _, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx' : x ∈ Set.Icc (0 : ℝ) 2 := by simpa using hx
    simp [g, Set.indicator_of_mem hx']
  · have hzero : ∀ n : ℤ, ‖g (x - 1 * ((2 : ℤ) * n + ((ℓ n).1 : ℤ)))‖ ^ 2 = 0 := fun n ↦ by
      dsimp only [g, ℓ]
      rw [Set.indicator_of_notMem (counterexample_notMem_Icc hx n), norm_zero, zero_pow two_ne_zero]
    simp_rw [hzero, tsum_zero]

/-- Frame failure in the `[0, a * N]` counterexample to Example 3.5: for `g = 1_{[0, 2]}`,
`a = 1`, `N = 2`, `b = 1 / 2`, and `ℓ n = if n ≤ 0 then 0 else 1`, the mixed Gabor system
`irregGaborSystemLp (hg.toLp g) (fun n ↦ 2 * n + ℓ n) (1 / 2)` is not a Hilbert frame for
`L²(ℝ, ℂ)` for any bounds `A, B`. -/
theorem counterexample_example_3_5_not_frame :
    let g : ℝ → ℂ := (Set.Icc (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℂ))
    let ℓ : ℤ → Fin 2 := fun n ↦ if n ≤ 0 then 0 else 1
    ∃ hg : MemLp g 2 volume, ∀ A B : ℝ,
      ¬ InnerProductSpace.IsHilbertFrame ℂ
        (irregGaborSystemLp (hg.toLp g) (fun n : ℤ ↦ 1 * ((2 : ℤ) * n + ((ℓ n).1 : ℤ))) (1 / 2))
        A B := by
  intro g ℓ
  obtain ⟨hg_mem, _, _, _⟩ := counterexample_example_3_5_lower_bound
  refine ⟨hg_mem, fun A B hframe ↦ ?_⟩
  let f : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 measurableSet_Ioo
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (1 : ℂ) (s := Set.Ioo (2 : ℝ) 3)
  have hf_norm : ‖f‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp [Measure.real, Real.volume_Ioo]
    norm_num
  have hinner0 : ∀ nm : ℤ × ℤ,
      ⟪irregGaborSystemLp (hg_mem.toLp g) (fun n : ℤ ↦ 1 * ((2 : ℤ) * n + ((ℓ n).1 : ℤ)))
        (1 / 2) nm, f⟫_ℂ = 0 := by
    rintro ⟨n, m⟩
    rw [irregGaborSystemLp_apply, L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_timeFreqShiftLp_toLp (1 * ((2 : ℤ) * n + ((ℓ n).1 : ℤ)))
      ((1 / 2 : ℝ) * (m : ℝ)) hg_mem,
      (indicatorConstLp_coeFn : (⇑f : ℝ → ℂ) =ᵐ[volume] _)] with x hgx hfx
    rw [hgx, hfx, timeFreqShiftFun_apply]
    by_cases hx : x ∈ Set.Ioo (2 : ℝ) 3
    · dsimp only [g, ℓ]
      rw [Set.indicator_of_notMem (counterexample_notMem_Icc hx n), mul_zero, inner_zero_left]
      rfl
    · rw [Set.indicator_of_notMem hx, inner_zero_right]
      rfl
  have hfr := isHilbertFrame_iff.mp hframe
  have hlow := (hfr.2.2 f).2.1
  simp_rw [hinner0, norm_zero, zero_pow two_ne_zero, tsum_zero] at hlow
  rw [hf_norm, one_pow, mul_one] at hlow
  linarith [hfr.1]

/-! ### Gabor vs. wavelet universal-`N` splitting obstruction (Remark 3.6(i)) -/

/-- **Gabor sub-lattice density obstruction (Remark 3.6(i))**: for every window
`g ∈ L²(ℝ, ℂ)` and every fixed `a > 0`, `b > 0`, it is impossible for the sub-lattice Gabor
system `gaborSystemLp g (a * N) b` to be a Gabor frame simultaneously for all `N > 0` (since
`(a * N) * b > 1` for `N > (a * b)⁻¹`). -/
theorem not_forall_pos_isGaborFrameLp_sublattice (g : Lp ℂ 2 (volume : Measure ℝ))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ ∀ N : ℕ, 0 < N → IsGaborFrameLp g (a * (N : ℝ)) b := by
  intro hall
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (a * b)⁻¹
  let N : ℕ := N₀ + 1
  have hN : 0 < N := Nat.succ_pos N₀
  have haN : 0 < a * (N : ℝ) := mul_pos ha (Nat.cast_pos.mpr hN)
  have hle := isGaborFrameLp_mul_le_one haN hb (hall N hN)
  have hab : 0 < a * b := mul_pos ha hb
  have hgt : 1 < (a * (N : ℝ)) * b := by
    have hN_gt : (a * b)⁻¹ < (N : ℝ) := hN₀.trans (by exact_mod_cast Nat.lt_succ_self N₀)
    have h1 : (N : ℝ)⁻¹ < a * b := (inv_lt_comm₀ hab (Nat.cast_pos.mpr hN)).mp hN_gt
    have h2 : 1 < (a * b) * (N : ℝ) := (inv_lt_iff_one_lt_mul₀ (Nat.cast_pos.mpr hN)).mp h1
    linarith [show (a * (N : ℝ)) * b = (a * b) * (N : ℝ) by ring]
  linarith

/-- Function-level Gabor sub-lattice density obstruction (Remark 3.6(i)): for every `g : ℝ → ℂ`
and every fixed `a > 0`, `b > 0`, `IsGaborFrame g (a * N) b` fails for sufficiently large `N`. -/
theorem not_forall_pos_isGaborFrame_sublattice (g : ℝ → ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ ∀ N : ℕ, 0 < N → IsGaborFrame g (a * (N : ℝ)) b :=
  fun hall ↦ by
    obtain ⟨hg, _⟩ := isGaborFrame_iff.mp (hall 1 one_pos)
    exact not_forall_pos_isGaborFrameLp_sublattice (hg.toLp g) ha hb fun N hN ↦
      (isGaborFrame_iff.mp (hall N hN)).2

/-! ### Modulation-partition Gabor weaving via Fourier transform (Remark 3.6(ii)) -/

/-- The closed Gabor translation subspace
`W_m = closure (span {E_{m b} T_{n a} g | n ∈ ℤ})` in `L²(ℝ, ℂ)` (Remark 3.6(ii)). -/
def gaborTranslationSubspace (g : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (m : ℤ) :
    ClosedSubmodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  (Submodule.span ℂ (Set.range fun n : ℤ ↦
    timeFreqShiftLp (a * (n : ℝ)) (b * (m : ℝ)) g)).closure

/-- Definitional equation for `gaborTranslationSubspace`. -/
theorem gaborTranslationSubspace_def (g : Lp ℂ 2 (volume : Measure ℝ)) (a b : ℝ) (m : ℤ) :
    gaborTranslationSubspace g a b m =
      (Submodule.span ℂ (Set.range fun n : ℤ ↦
        timeFreqShiftLp (a * (n : ℝ)) (b * (m : ℝ)) g)).closure := by rfl

/-- Fourier intertwining of Gabor translation and modulation subspaces (Remark 3.6(ii)):
`𝓕 (W_m(g, a, b)) = V_m(𝓕 g, b, a)`. -/
theorem mapEquiv_fourierTransform_gaborTranslationSubspace (g : Lp ℂ 2 (volume : Measure ℝ))
    (a b : ℝ) (m : ℤ) :
    (gaborTranslationSubspace g a b m).mapEquiv
        (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv =
      gaborModulationSubspace (Lp.fourierTransformₗᵢ ℝ ℂ g) b a m := by
  let e := (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv
  apply ClosedSubmodule.toSubmodule_injective
  ext f
  rw [gaborTranslationSubspace_def, gaborModulationSubspace_def, ClosedSubmodule.mapEquiv_apply]
  change f ∈ ((Submodule.span ℂ (Set.range fun n : ℤ ↦
      timeFreqShiftLp (a * (n : ℝ)) (b * (m : ℝ)) g)).topologicalClosure.map
      e.toLinearEquiv.toLinearMap : Set (Lp ℂ 2 (volume : Measure ℝ))) ↔
    f ∈ (Submodule.span ℂ (Set.range fun m_1 : ℤ ↦
      timeFreqShiftLp (b * (m : ℝ)) (a * (m_1 : ℝ))
        (Lp.fourierTransformₗᵢ ℝ ℂ g))).topologicalClosure
  have himg : ((Submodule.span ℂ (Set.range fun n : ℤ ↦
      timeFreqShiftLp (a * (n : ℝ)) (b * (m : ℝ)) g)).topologicalClosure.map
      e.toLinearEquiv.toLinearMap : Set (Lp ℂ 2 (volume : Measure ℝ))) =
      closure ((Submodule.span ℂ (Set.range fun n : ℤ ↦
        timeFreqShiftLp (a * (n : ℝ)) (b * (m : ℝ)) g)).map e.toLinearEquiv.toLinearMap :
        Set (Lp ℂ 2 (volume : Measure ℝ))) := by
    rw [Submodule.map_coe, Submodule.topologicalClosure_coe]
    change ⇑e.toHomeomorph '' _ = _
    rw [e.toHomeomorph.image_closure, Submodule.map_coe]
    rfl
  rw [himg, ← Submodule.topologicalClosure_coe, SetLike.mem_coe, Submodule.map_span]
  suffices hsp : Submodule.span ℂ (⇑e.toLinearEquiv.toLinearMap ''
      Set.range fun n : ℤ ↦ timeFreqShiftLp (a * (n : ℝ)) (b * (m : ℝ)) g) =
    Submodule.span ℂ (Set.range fun m_1 : ℤ ↦
      timeFreqShiftLp (b * (m : ℝ)) (a * (m_1 : ℝ)) (Lp.fourierTransformₗᵢ ℝ ℂ g)) by
    rw [hsp]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    change (Lp.fourierTransformₗᵢ ℝ ℂ) (timeFreqShiftLp (a * (n : ℝ)) (b * (m : ℝ)) g) ∈ _
    rw [fourierTransform_timeFreqShiftLp]
    have h1 : -(a * (n : ℝ)) = a * ((-n : ℤ) : ℝ) := by push_cast; ring
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨-n, rfl⟩)
  · rintro _ ⟨n, rfl⟩
    change timeFreqShiftLp (b * (m : ℝ)) (a * (n : ℝ)) (Lp.fourierTransformₗᵢ ℝ ℂ g) ∈ _
    let c : ℂ := Complex.exp (2 * Real.pi * Complex.I *
      ((a * ((-n : ℤ) : ℝ) : ℝ) : ℂ) * ((b * (m : ℝ) : ℝ) : ℂ))
    have hc : c ≠ 0 := Complex.exp_ne_zero _
    have h1 : a * (n : ℝ) = -(a * ((-n : ℤ) : ℝ)) := by push_cast; ring
    have heq : timeFreqShiftLp (b * (m : ℝ)) (a * (n : ℝ)) (Lp.fourierTransformₗᵢ ℝ ℂ g) =
        c⁻¹ • (Lp.fourierTransformₗᵢ ℝ ℂ)
          (timeFreqShiftLp (a * ((-n : ℤ) : ℝ)) (b * (m : ℝ)) g) := by
      rw [fourierTransform_timeFreqShiftLp, h1]
      dsimp only [c]
      rw [inv_smul_smul₀ hc]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨timeFreqShiftLp (a * ((-n : ℤ) : ℝ)) (b * (m : ℝ)) g, ⟨-n, rfl⟩, rfl⟩)

/-- **Modulation-partition Gabor weaving via Fourier transform (Remark 3.6(ii))**: if `g : ℝ → ℂ`
lies in `L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)` and its Fourier transform `𝓕 g` is bounded, supported in `[u, v]`
(`u < v`), and satisfies `ε ≤ ‖𝓕 g γ‖` on `[0, b * (2 * N - 1)]` (`b > 0`, `N > 0`, `ε > 0`), then
for every `0 < a ≤ (v - u)⁻¹`, the `N` modulation-residue families
`ℓ ↦ (m ↦ gaborTranslationSubspace (hg_mem.toLp g) a b ((N : ℤ) * m + (ℓ.1 : ℤ)))` are woven
information packets in `L²(ℝ, ℂ)`. -/
theorem areWovenInformationPackets_gaborTranslationSubspace {g : ℝ → ℂ}
    (hg_int : Integrable g volume) (hg_mem : MemLp g 2 volume)
    {u v : ℝ} (huv : u < v) (hsupp : ∀ γ : ℝ, γ ∉ Set.Icc u v → 𝓕 g γ = 0)
    {M ε : ℝ} (hε : 0 < ε) (hbd : ∀ γ : ℝ, ‖𝓕 g γ‖ ≤ M)
    {b : ℝ} (hb : 0 < b) {N : ℕ} (hN : 0 < N)
    (hlow : ∀ γ ∈ Set.Icc (0 : ℝ) (b * (2 * (N : ℝ) - 1)), ε ≤ ‖𝓕 g γ‖)
    {a : ℝ} (ha : a ∈ Set.Ioc 0 (v - u)⁻¹) :
    AreWovenInformationPackets
      (fun (ℓ : Fin N) (m : ℤ) ↦
        gaborTranslationSubspace (hg_mem.toLp g) a b ((N : ℤ) * m + (ℓ.1 : ℤ))) := by
  have hF_mem : MemLp (𝓕 g) 2 volume := by
    have hae := hg_int.coeFn_fourier_toLp hg_mem
    exact (Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ (hg_mem.toLp g))).ae_eq hae
  have hF_eq : hF_mem.toLp (𝓕 g) = Lp.fourierTransformₗᵢ ℝ ℂ (hg_mem.toLp g) := by
    apply Lp.ext
    exact hF_mem.coeFn_toLp.trans (hg_int.coeFn_fourier_toLp hg_mem).symm
  have hwoven_hat := areWovenInformationPackets_gaborModulationSubspace hF_mem huv hsupp
    hε (.of_forall hbd) hb hN (.of_forall hlow) ha
  rw [hF_eq] at hwoven_hat
  refine areWovenInformationPackets_iff_forall_choice.mpr fun ℓ ↦ ?_
  have hchoice := (areWovenInformationPackets_iff_forall_choice.mp hwoven_hat) ℓ
  have hmap := isInformationPacket_mapEquiv_iff
    (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv
    (W := fun m : ℤ ↦ gaborTranslationSubspace (hg_mem.toLp g) a b ((N : ℤ) * m + ((ℓ m).1 : ℤ)))
  refine hmap.mp ?_
  simpa only [Function.comp_def, mapEquiv_fourierTransform_gaborTranslationSubspace] using hchoice

end
end

end Papers.arxiv_2509_07503
