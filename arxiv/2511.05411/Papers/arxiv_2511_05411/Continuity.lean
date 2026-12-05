module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zsolt Páles and Paweł Pasteczka,
"Hölder- and Minkowski-type inequalities for generalized quasi-arithmetic means",
arXiv:2511.05411 (v1), https://arxiv.org/abs/2511.05411.
Original paper copyright (c) 2025 Zsolt Páles and Paweł Pasteczka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuasiArithmeticMean.Basic
public import Papers.arxiv_2511_05411.Preliminaries

import Mathlib.Analysis.Real.Cardinality

/-!
# Automatic Continuity for Generalized Quasi-Arithmetic Mean Inequalities

Automatic continuity of the generating functions $f_1, \dots, f_k$, the outer generator $f_0$ on
$\varphi(I)$, and the multivariable operation $\varphi \colon I_1 \times \dots \times I_k \to I_0$
under the $n$-variable generalized quasi-arithmetic mean inequality
$$
  A_{f_0}^{[n]}\big(\varphi(x_1), \dots, \varphi(x_n)\big)
  \le \varphi\Big(A_{f_1}^{[n]}(x_{1,1}, \dots, x_{n,1}), \dots,
    A_{f_k}^{[n]}(x_{1,k}, \dots, x_{n,k})\Big),
$$
together with compiling counterexamples establishing the sharpness of the hypotheses, formalized in
Lean with standard axioms for Zsolt Páles and Paweł Pasteczka, *"Hölder- and Minkowski-type
inequalities for generalized quasi-arithmetic means"* (`arXiv:2511.05411v1`).

## Main declarations

- `genQuasiArithMean_comp_slice_le`: one-dimensional coordinate-slice reduction from the
  multivariable inequality to $A_{f_0 \circ \psi_{z, \ell}}^{[n]} \le A_{f_\ell}^{[n]}$ for
  $\psi_{z, \ell}(t) = \varphi(z[\ell \mapsto t])$.
- `continuous_of_genQuasiArithMean_comp_le`: for $k > 1$, $n > 1$, strictly increasing
  generators $f_0, f_1, \dots, f_k$ on nonempty open intervals, and separately strictly monotone,
  separately lower semicontinuous $\varphi \colon \prod_j I_j \to I_0$ satisfying the $n$-variable
  mean inequality, every $f_j$ ($j \in \{1, \dots, k\}$) is continuous, $f_0$ is continuous at
  every point of $\mathrm{range}(\varphi)$ (hence continuous on $\mathrm{range}(\varphi)$), and
  $\varphi$ is jointly continuous.
- `continuous_of_genQuasiArithMean_comp_le_of_isSeparatelyContinuous`: specialization of
  `continuous_of_genQuasiArithMean_comp_le` assuming `IsSeparatelyContinuous` on $\varphi$.
- `continuous_of_genQuasiArithMean_comp_le_witness`: non-degenerate $k = 2$, $n = 2$ intended-domain
  witness on $(0, \infty)$ satisfying all joint hypotheses and conclusions of
  `continuous_of_genQuasiArithMean_comp_le`.
- `upperSemicontinuous_iooJumpGen`, `le_iooJumpGen_genInv`: upper semicontinuity of the
  jump generator `Real.iooJumpGen` on $(-1, 1)$ and the upper inverse inequality
  $u \le f(f^{(-1)}(u))$ on $\mathrm{conv}(f((-1, 1)))$.
- `thm_cont_k_eq_one_counterexample`: for $k = 1$, taking $I_0 = I_1 = (-1, 1)$,
  $f_0 = f_1 = \text{`Real.iooJumpGen`}$, and $\varphi(x) = x_0$ satisfies all hypotheses for
  $k = 1$ (with continuous $\varphi$) while $f_1$ is discontinuous and $f_0$ is not continuous on
  $\mathrm{range}(\varphi)$.
- `thm_cont_discontinuous_phi_counterexample`: for $k = 2$ and any $n > 0$, taking
  $I_0 = \mathbb{R}$, $I_1 = I_2 = (-1, 1)$, $f_0 = \mathrm{id}$,
  $f_1 = f_2 = \text{`Real.iooJumpGen`}$, and $\varphi(x_0, x_1) = f_1(x_0) + f_2(x_1)$ gives a
  separately strictly monotone, upper semicontinuous map satisfying the $n$-variable mean
  inequality while $f_1$, $f_2$, and $\varphi$ are all discontinuous.

## Source correspondence

- `PalPas25-HolMin.tex` (`arXiv:2511.05411v1`):
  - Section 3, Theorem 3.2, Equation (3.9), and Equation (3.10):
    `genQuasiArithMean_comp_slice_le`, `continuous_of_genQuasiArithMean_comp_le`, and
    `continuous_of_genQuasiArithMean_comp_le_of_isSeparatelyContinuous`.

## Formalization notes

- Two statement discrepancies in Theorem 3.2 are recorded and witnessed by counterexamples in this
  module:
  1. *Dimension bound $1 < k$*: Theorem 3.2 states $k \in \mathbb{N}$ ($\{1, 2, \dots\}$), whereas
     the uncountability argument varies coordinates other than $\ell$ and requires at least two
     coordinates ($k \ge 2$). When $k = 1$, $\varphi = \mathrm{id}$, and $f_0 = f_1$ is any
     discontinuous strictly increasing function on an open interval, (3.9) holds with equality
     while $f_0$ and $f_1$ are discontinuous (`thm_cont_k_eq_one_counterexample`).
  2. *Separate lower semicontinuity of $\varphi$*: The equality of continuity sets
     $C_{f_0 \circ \psi_{z, \ell}} = C_{f_\ell}$ shows that if $f_\ell$ is discontinuous at $x_0$,
     then $f_0 \circ \psi_{z, \ell}$ is discontinuous at $x_0$. Without a lower semicontinuity
     assumption on the coordinate slices of $\varphi$, this discontinuity can occur in
     $\psi_{z, \ell}$ at $x_0$ even when $f_0$ is everywhere smooth: for $k = 2$, $f_0(u) = u$ on
     $\mathbb{R}$, $f_1 = f_2 = \text{`Real.iooJumpGen`}$ on $(-1, 1)$, and
     $\varphi(x_1, x_2) = f_1(x_1) + f_2(x_2)$, the map $\varphi$ is separately strictly increasing
     and upper semicontinuous and satisfies (3.9) for every $n \ge 1$, yet $f_1$, $f_2$, and
     $\varphi$ are discontinuous (`thm_cont_discontinuous_phi_counterexample`). Assuming
     `IsSeparatelyLowerSemicontinuous` on $\varphi$ rules out slice jumps at continuity points
     of $f_0$ and yields the full conclusion (`continuous_of_genQuasiArithMean_comp_le`).
-/

@[expose] public section

namespace Papers.arxiv_2511_05411

open Filter Finset Real Set Topology

/-! ### 1. Coordinate-Slice Reduction and Upgrade Lemmas -/

section AutomaticContinuity

/-- One-dimensional coordinate-slice reduction: if $\varphi \colon \prod_j I_j \to I_0$ is
separately strictly monotone and satisfies the $n$-variable generalized quasi-arithmetic mean
inequality ($0 < n$), then for every basepoint $z$ and coordinate $\ell$, the slice
$\psi(t) = \varphi(z[\ell \mapsto t])$ satisfies both
$A_{f_0}^{[n]}(\psi \circ y) \le \psi(A_{f_\ell}^{[n]}(y))$ and
$A_{f_0 \circ \psi}^{[n]}(y) \le A_{f_\ell}^{[n]}(y)$ for all
$y \colon \mathrm{Fin}\, n \to I_\ell$. -/
theorem genQuasiArithMean_comp_slice_le
    {k : ℕ} {I₀ : Set ℝ} [Nonempty I₀] [I₀.OrdConnected]
    {I : Fin k → Set ℝ} [∀ j, Nonempty (I j)] [∀ j, (I j).OrdConnected]
    {f₀ : I₀ → ℝ} (hf₀ : StrictMono f₀)
    {f : ∀ j, I j → ℝ} (hf : ∀ j, StrictMono (f j))
    {φ : (∀ j, I j) → I₀} (hφ_mono : IsSeparatelyStrictMono φ)
    {n : ℕ} (hn : 0 < n)
    (hineq : ∀ x : Fin n → ∀ j, I j,
      genQuasiArithMean f₀ n (fun i ↦ φ (x i)) ≤
        φ (fun j ↦ genQuasiArithMean (f j) n (fun i ↦ x i j)))
    (z : ∀ j, I j) (ℓ : Fin k) (y : Fin n → I ℓ) :
    genQuasiArithMean f₀ n (fun i ↦ φ (Function.update z ℓ (y i))) ≤
        φ (Function.update z ℓ (genQuasiArithMean (f ℓ) n y)) ∧
      genQuasiArithMean (fun t ↦ f₀ (φ (Function.update z ℓ t))) n y ≤
        genQuasiArithMean (f ℓ) n y := by
  let ψ : I ℓ → I₀ := fun t ↦ φ (Function.update z ℓ t)
  have hψ : StrictMono ψ := hφ_mono.strictMono_update z ℓ
  have hψR : StrictMono (Subtype.val ∘ ψ) := fun _ _ hab ↦ hψ hab
  have hcoord : (fun j ↦ genQuasiArithMean (f j) n (fun i ↦ Function.update z ℓ (y i) j)) =
      Function.update z ℓ (genQuasiArithMean (f ℓ) n y) := by
    ext j
    rcases eq_or_ne j ℓ with rfl | hj
    · simp
    · simp [Function.update_of_ne hj, genQuasiArithMean_const (hf j) hn (z j)]
  have hslice : genQuasiArithMean f₀ n (ψ ∘ y) ≤ ψ (genQuasiArithMean (f ℓ) n y) := by
    simpa only [ψ, Function.comp_def, hcoord] using hineq fun i ↦ Function.update z ℓ (y i)
  refine ⟨hslice, ?_⟩
  have hinv := monotoneOn_genInv hψR
    (genQuasiArithMean_mem_convexHull_range_comp ψ hf₀ hn y)
    (mem_convexHull_range_self (Subtype.val ∘ ψ) (genQuasiArithMean (f ℓ) n y))
    (Subtype.coe_le_coe.mpr hslice)
  rwa [genInv_genQuasiArithMean_comp hψ hf₀ hn y,
    genInv_apply hψR (genQuasiArithMean (f ℓ) n y)] at hinv

private lemma lowerSemicontinuousAt_coe_of_isOpen {X : Type*} [TopologicalSpace X]
    {I₀ : Set ℝ} [I₀.OrdConnected] (hI₀ : IsOpen I₀) {ψ : X → I₀} {x₀ : X}
    (hψ : LowerSemicontinuousAt ψ x₀) :
    LowerSemicontinuousAt (Subtype.val ∘ ψ) x₀ := by
  rw [lowerSemicontinuousAt_iff]
  intro c hc
  obtain ⟨u₀, hu₀⟩ := exists_lt_of_isOpen hI₀ (ψ x₀)
  have hu₀_lt : (u₀ : ℝ) < (ψ x₀ : ℝ) := hu₀
  let m : ℝ := max c (u₀ : ℝ)
  have hm_lt : m < (ψ x₀ : ℝ) := max_lt hc hu₀_lt
  let y : I₀ := ⟨m, Set.OrdConnected.out' u₀.2 (ψ x₀).2 ⟨le_max_right _ _, hm_lt.le⟩⟩
  filter_upwards [lowerSemicontinuousAt_iff.mp hψ y hm_lt] with x hx
  exact (le_max_left c (u₀ : ℝ)).trans_lt hx

private lemma sum_apply_update_two {α : Type*} (h : α → ℝ) {n : ℕ} (hn : 1 < n) (a b c : α) :
    ∑ i : Fin n,
      h (Function.update (Function.update (fun _ : Fin n ↦ c) ⟨0, zero_lt_one.trans hn⟩ a)
        ⟨1, hn⟩ b i) = h a + h b + ((n : ℝ) - 2) * h c := by
  let i₀ : Fin n := ⟨0, zero_lt_one.trans hn⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hi₀₁ : i₀ ≠ i₁ := fun heq ↦ absurd (congrArg Fin.val heq) (by norm_num)
  let y : Fin n → α := Function.update (Function.update (fun _ : Fin n ↦ c) i₀ a) i₁ b
  have hsub : ∑ i : Fin n, (h (y i) - h c) = (h a - h c) + (h b - h c) := by
    rw [← Finset.sum_subset (s₁ := {i₀, i₁}) (Finset.subset_univ _) fun i _ hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [y, hi.1, hi.2]]
    rw [Finset.sum_pair hi₀₁]
    simp [y, hi₀₁]
  have hsum_c : ∑ _i : Fin n, h c = (n : ℝ) * h c := by simp
  rw [Finset.sum_sub_distrib, hsum_c] at hsub
  change ∑ i : Fin n, h (y i) = h a + h b + ((n : ℝ) - 2) * h c
  linarith

private lemma continuousAt_of_lowerSemicontinuousAt_of_genQuasiArithMean_comp_le
    {I₀ J : Set ℝ} [Nonempty I₀] [I₀.OrdConnected] (hI₀ : IsOpen I₀)
    [Nonempty J] [J.OrdConnected] (hJ : IsOpen J)
    {f₀ : I₀ → ℝ} (hf₀ : StrictMono f₀) {g : J → ℝ} (hg : StrictMono g)
    {ψ : J → I₀} (hψ : StrictMono ψ) {n : ℕ} (hn : 1 < n)
    (hineq : ∀ y : Fin n → J,
      genQuasiArithMean f₀ n (ψ ∘ y) ≤ ψ (genQuasiArithMean g n y))
    {x₀ : J} (hψ_lsc : LowerSemicontinuousAt ψ x₀) (hf₀_cont : ContinuousAt f₀ (ψ x₀)) :
    ContinuousAt ψ x₀ := by
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hnR_two : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let ψR : J → ℝ := Subtype.val ∘ ψ
  have hψR : StrictMono ψR := fun _ _ hab ↦ hψ hab
  have hlb_ψ : IsLocallyBoundedOn ψR univ := Monotone.isLocallyBoundedOn_univ hJ hψR.monotone
  have hψR_lsc : LowerSemicontinuousAt ψR x₀ := lowerSemicontinuousAt_coe_of_isOpen hI₀ hψ_lsc
  suffices hψR_cont : ContinuousAt ψR x₀ from
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hψR_cont
  by_contra hnot_cont
  have hne_env : lscEnvelope univ ψR x₀ ≠ uscEnvelope univ ψR x₀ :=
    mt (continuousAt_iff_lscEnvelope_eq_uscEnvelope hlb_ψ).mpr hnot_cont
  rw [(lowerSemicontinuousAt_iff_lscEnvelope_univ_eq hlb_ψ).mp hψR_lsc] at hne_env
  have hjump : (ψ x₀ : ℝ) < uscEnvelope univ ψR x₀ :=
    lt_of_le_of_ne (le_uscEnvelope_univ hlb_ψ x₀) hne_env
  obtain ⟨x₁, hx₁⟩ := exists_gt_of_isOpen hJ x₀
  have hb_le : uscEnvelope univ ψR x₀ ≤ (ψ x₁ : ℝ) :=
    Monotone.uscEnvelope_univ_le_of_lt hψR.monotone hx₁
  let wR : ℝ := ((ψ x₀ : ℝ) + uscEnvelope univ ψR x₀) / 2
  have hwR_gt : (ψ x₀ : ℝ) < wR := by dsimp only [wR]; linarith
  have hwR_lt : wR < uscEnvelope univ ψR x₀ := by dsimp only [wR]; linarith
  have hw_mem : wR ∈ I₀ :=
    Set.OrdConnected.out' (ψ x₀).2 (ψ x₁).2 ⟨hwR_gt.le, hwR_lt.le.trans hb_le⟩
  let w : I₀ := ⟨wR, hw_mem⟩
  have hw_gt : ψ x₀ < w := hwR_gt
  have hε : 0 < f₀ w - f₀ (ψ x₀) := sub_pos.mpr (hf₀ hw_gt)
  obtain ⟨δ, hδ, hδ_f₀⟩ := Metric.continuousAt_iff.mp hf₀_cont (f₀ w - f₀ (ψ x₀)) hε
  obtain ⟨r₁, hr₁, h_lsc_ball⟩ := Metric.eventually_nhds_iff.mp
    (lowerSemicontinuousAt_iff.mp hψR_lsc ((ψ x₀ : ℝ) - δ) (sub_lt_self _ hδ))
  obtain ⟨r₂, hr₂, hJ_ball⟩ := Metric.isOpen_iff.mp hJ x₀.1 x₀.2
  let s : ℝ := min r₁ r₂ / 2
  have hs_pos : 0 < s := half_pos (lt_min hr₁ hr₂)
  have hs_r₁ : s < r₁ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _)
  have hs_r₂ : s < r₂ := (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _)
  have hxL_mem : x₀.1 - s ∈ J := by
    refine hJ_ball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hs_pos]
    exact hs_r₂
  let xL : J := ⟨x₀.1 - s, hxL_mem⟩
  have hxL_lt : xL < x₀ := show x₀.1 - s < x₀.1 by linarith
  have hxL_dist : dist xL x₀ < r₁ := by
    change |x₀.1 - s - x₀.1| < r₁
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hs_pos]
    exact hs_r₁
  have hψ_xL_gt : (ψ x₀ : ℝ) - δ < (ψ xL : ℝ) := h_lsc_ball hxL_dist
  have hψ_xL_lt : (ψ xL : ℝ) < (ψ x₀ : ℝ) := hψ hxL_lt
  have hψ_dist : dist (ψ xL) (ψ x₀) < δ := by
    change |(ψ xL : ℝ) - (ψ x₀ : ℝ)| < δ
    rw [abs_lt]
    constructor <;> linarith
  have hf₀_xL : 2 * f₀ (ψ x₀) < f₀ (ψ xL) + f₀ w := by
    have hd := hδ_f₀ hψ_dist
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hlb_g : IsLocallyBoundedOn g univ := Monotone.isLocallyBoundedOn_univ hJ hg.monotone
  have hg_le_usc : g x₀ ≤ uscEnvelope univ g x₀ := le_uscEnvelope_univ hlb_g x₀
  have hbound_right : ∀ xR : J, x₀ < xR → 2 * uscEnvelope univ g x₀ - g xL ≤ g xR := by
    intro xR hxR
    have hw_lt_xR : w < ψ xR :=
      hwR_lt.trans_le (Monotone.uscEnvelope_univ_le_of_lt hψR.monotone hxR)
    have hf₀_xR : f₀ w < f₀ (ψ xR) := hf₀ hw_lt_xR
    let y : Fin n → J :=
      Function.update (Function.update (fun _ : Fin n ↦ x₀) ⟨0, hn_pos⟩ xL) ⟨1, hn⟩ xR
    have hsum_f₀ : ∑ i : Fin n, f₀ (ψ (y i)) =
        f₀ (ψ xL) + f₀ (ψ xR) + ((n : ℝ) - 2) * f₀ (ψ x₀) :=
      sum_apply_update_two (f₀ ∘ ψ) hn xL xR x₀
    have havg_f₀ : f₀ (ψ x₀) < (∑ i : Fin n, f₀ (ψ (y i))) / (n : ℝ) := by
      rw [hsum_f₀, lt_div_iff₀ hnR_pos]
      linarith
    have hmean_f₀ : ψ x₀ < genQuasiArithMean f₀ n (ψ ∘ y) :=
      (lt_genQuasiArithMean_iff_of_continuousAt hI₀ hf₀ hn_pos hf₀_cont).mpr havg_f₀
    have hmean_g : x₀ < genQuasiArithMean g n y :=
      hψ.lt_iff_lt.mp (hmean_f₀.trans_le (hineq y))
    have havg_g : uscEnvelope univ g x₀ < (∑ i : Fin n, g (y i)) / (n : ℝ) :=
      (lt_genQuasiArithMean_iff hJ hg hn_pos).mp hmean_g
    rw [sum_apply_update_two g hn xL xR x₀, lt_div_iff₀ hnR_pos] at havg_g
    have hmul : ((n : ℝ) - 2) * g x₀ ≤ ((n : ℝ) - 2) * uscEnvelope univ g x₀ :=
      mul_le_mul_of_nonneg_left hg_le_usc (by linarith)
    linarith
  have husc_le : 2 * uscEnvelope univ g x₀ - g xL ≤ sInf (g '' Ioi x₀) := by
    refine le_csInf ⟨g x₁, x₁, hx₁, rfl⟩ ?_
    rintro _ ⟨xR, hxR : x₀ < xR, rfl⟩
    exact hbound_right xR hxR
  rw [← Monotone.uscEnvelope_univ_eq_sInf hJ hg.monotone x₀] at husc_le
  have hg_lt : g xL < g x₀ := hg hxL_lt
  linarith

private lemma exists_continuousAt_comp_strictMono {J I₀ : Set ℝ} [Nonempty J]
    [I₀.OrdConnected] (hJ : IsOpen J) {f₀ : I₀ → ℝ} (hf₀ : StrictMono f₀)
    {θ : J → I₀} (hθ : StrictMono θ) :
    ∃ w : J, ContinuousAt f₀ (θ w) := by
  by_contra! hnot
  have hcnt_sub : (Set.univ : Set J).Countable := by
    have hpre : θ ⁻¹' {y : I₀ | ¬ ContinuousAt f₀ y} = Set.univ :=
      Set.eq_univ_of_forall fun w ↦ hnot w
    rw [← hpre]
    exact (Monotone.countable_not_continuousAt_subtype hf₀.monotone).preimage hθ.injective
  have hcnt_J : J.Countable := by
    rw [← Subtype.coe_image_univ J]
    exact hcnt_sub.image Subtype.val
  obtain ⟨p₀⟩ := ‹Nonempty J›
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ p₀.1 p₀.2
  have hsub : Set.Ioo (p₀.1 - r) (p₀.1 + r) ⊆ J := Real.ball_eq_Ioo p₀.1 r ▸ hball
  have hle : p₀.1 + r ≤ p₀.1 - r := Cardinal.Real.Ioo_countable_iff.mp (hcnt_J.mono hsub)
  linarith

private lemma continuous_and_continuousAt_of_continuous_comp
    {I₀ J : Set ℝ} [Nonempty I₀] [I₀.OrdConnected] [J.OrdConnected] (hJ : IsOpen J)
    {f₀ : I₀ → ℝ} (hf₀ : StrictMono f₀) {ψ : J → I₀} (hψ : StrictMono ψ)
    (hcomp : Continuous (f₀ ∘ ψ)) :
    Continuous ψ ∧ ∀ x : J, ContinuousAt f₀ (ψ x) := by
  have hψ_cont : Continuous ψ := by
    have h := (continuousOn_genInv hf₀).comp_continuous hcomp
      fun x ↦ mem_convexHull_range_self f₀ (ψ x)
    exact h.congr fun x ↦ genInv_apply hf₀ (ψ x)
  refine ⟨hψ_cont, fun x ↦ ?_⟩
  have hψR : StrictMono (Subtype.val ∘ ψ) := fun _ _ hab ↦ hψ hab
  have hψR_cont : Continuous (Subtype.val ∘ ψ) := continuous_subtype_val.comp hψ_cont
  let e : J ≃ₜ Set.range (Subtype.val ∘ ψ) := StrictMono.homeomorphRange hψR hψR_cont
  have hopen_R : IsOpen (Set.range (Subtype.val ∘ ψ)) :=
    StrictMono.isOpen_range_of_isOpen hJ hψR hψR_cont
  have hpre : Subtype.val ⁻¹' Set.range (Subtype.val ∘ ψ) = Set.range ψ := by
    ext y
    simp [Subtype.ext_iff]
  have hopen : IsOpen (Set.range ψ) := hpre ▸ hopen_R.preimage continuous_subtype_val
  let ι : Set.range ψ → Set.range (Subtype.val ∘ ψ) := fun u ↦
    ⟨(u.1 : ℝ), by obtain ⟨t, ht⟩ := u.2; exact ⟨t, congrArg Subtype.val ht⟩⟩
  have hι : Continuous ι :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  have hrest : Continuous ((Set.range ψ).domRestrict f₀) := by
    refine (hcomp.comp (e.continuous_symm.comp hι)).congr ?_
    rintro ⟨_, t, rfl⟩
    have he : e.symm (ι ⟨ψ t, t, rfl⟩) = t :=
      StrictMono.homeomorphRange_symm_apply hψR hψR_cont t
    simp only [Function.comp_apply, he]
    rfl
  exact (continuousOn_iff_continuous_domRestrict.mpr hrest).continuousAt (hopen.mem_nhds ⟨x, rfl⟩)

/-- Automatic continuity for multivariable generalized quasi-arithmetic mean inequalities: for
$k > 1$, $n > 1$, strictly increasing generators $f_0 \colon I_0 \to \mathbb{R}$ and
$f_j \colon I_j \to \mathbb{R}$ on nonempty open intervals, and separately strictly monotone,
separately lower semicontinuous $\varphi \colon \prod_j I_j \to I_0$ satisfying
$A_{f_0}^{[n]}(\varphi \circ x) \le \varphi(j \mapsto A_{f_j}^{[n]}(i \mapsto x_{i,j}))$, every
$f_j$ ($j \in \{1, \dots, k\}$) is continuous, $f_0$ is continuous at every point of
$\mathrm{range}(\varphi)$ (and hence continuous on $\mathrm{range}(\varphi)$), and $\varphi$ is
jointly continuous. -/
theorem continuous_of_genQuasiArithMean_comp_le
    {k : ℕ} (hk : 1 < k)
    {I₀ : Set ℝ} [Nonempty I₀] [I₀.OrdConnected] (hI₀ : IsOpen I₀)
    {I : Fin k → Set ℝ} [∀ j, Nonempty (I j)] [∀ j, (I j).OrdConnected]
    (hI : ∀ j, IsOpen (I j))
    {f₀ : I₀ → ℝ} (hf₀ : StrictMono f₀)
    {f : ∀ j, I j → ℝ} (hf : ∀ j, StrictMono (f j))
    {φ : (∀ j, I j) → I₀} (hφ_mono : IsSeparatelyStrictMono φ)
    (hφ_lsc : IsSeparatelyLowerSemicontinuous φ)
    {n : ℕ} (hn : 1 < n)
    (hineq : ∀ x : Fin n → ∀ j, I j,
      genQuasiArithMean f₀ n (fun i ↦ φ (x i)) ≤
        φ (fun j ↦ genQuasiArithMean (f j) n (fun i ↦ x i j))) :
    (∀ j : Fin k, Continuous (f j)) ∧ (∀ y ∈ Set.range φ, ContinuousAt f₀ y) ∧
      ContinuousOn f₀ (Set.range φ) ∧ Continuous φ := by
  have hn_pos : 0 < n := zero_lt_one.trans hn
  have hk_pos : 0 < k := zero_lt_one.trans hk
  have hf_cont : ∀ ℓ : Fin k, Continuous (f ℓ) := by
    intro ℓ
    rw [continuous_iff_continuousAt]
    intro x₀
    by_contra hnot_fℓ
    obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ' : Fin k, ℓ' ≠ ℓ := by
      rcases eq_or_ne ℓ ⟨0, hk_pos⟩ with rfl | hne
      · exact ⟨⟨1, hk⟩, fun h ↦ absurd (congrArg Fin.val h) (by norm_num)⟩
      · exact ⟨⟨0, hk_pos⟩, hne.symm⟩
    classical
    let z_arb : ∀ j, I j := fun j ↦ Classical.arbitrary (I j)
    let z₀ : ∀ j, I j := Function.update z_arb ℓ x₀
    obtain ⟨w₀, hw₀_cont⟩ := exists_continuousAt_comp_strictMono (hI ℓ') hf₀
      (hφ_mono.strictMono_update z₀ ℓ')
    let z : ∀ j, I j := Function.update z₀ ℓ' w₀
    have hzℓ : z ℓ = x₀ := by simp [z, z₀, Function.update_of_ne hℓ'.symm]
    have hupd_z : Function.update z ℓ x₀ = z := by rw [← hzℓ, Function.update_eq_self]
    let ψ : I ℓ → I₀ := fun t ↦ φ (Function.update z ℓ t)
    have hψ_mono : StrictMono ψ := hφ_mono.strictMono_update z ℓ
    have hf₀_ψx₀ : ContinuousAt f₀ (ψ x₀) := by simpa only [ψ, hupd_z, z] using hw₀_cont
    have hψ_cont : ContinuousAt ψ x₀ :=
      continuousAt_of_lowerSemicontinuousAt_of_genQuasiArithMean_comp_le hI₀ (hI ℓ) hf₀ (hf ℓ)
        hψ_mono hn
        (fun y ↦ (genQuasiArithMean_comp_slice_le hf₀ hf hφ_mono hn_pos hineq z ℓ y).1)
        (hφ_lsc z ℓ x₀) hf₀_ψx₀
    have hcomp_x₀ : ContinuousAt (f₀ ∘ ψ) x₀ := hf₀_ψx₀.comp hψ_cont
    have hfℓ_x₀ : ContinuousAt (f ℓ) x₀ :=
      (continuousAt_iff_of_genQuasiArithMean_le (hI ℓ) (hf₀.comp hψ_mono) (hf ℓ) hn
        (fun y ↦ (genQuasiArithMean_comp_slice_le hf₀ hf hφ_mono hn_pos hineq z ℓ y).2) x₀).mp
        hcomp_x₀
    exact hnot_fℓ hfℓ_x₀
  have hslice_reg : ∀ (z : ∀ j, I j) (ℓ : Fin k),
      Continuous (fun t ↦ φ (Function.update z ℓ t)) ∧
        ∀ t : I ℓ, ContinuousAt f₀ (φ (Function.update z ℓ t)) := by
    intro z ℓ
    let ψ : I ℓ → I₀ := fun t ↦ φ (Function.update z ℓ t)
    have hψ_mono : StrictMono ψ := hφ_mono.strictMono_update z ℓ
    have hcomp_cont : Continuous (f₀ ∘ ψ) := continuous_iff_continuousAt.mpr fun t ↦
      (continuousAt_iff_of_genQuasiArithMean_le (hI ℓ) (hf₀.comp hψ_mono) (hf ℓ) hn
        (fun y ↦ (genQuasiArithMean_comp_slice_le hf₀ hf hφ_mono hn_pos hineq z ℓ y).2) t).mpr
        (hf_cont ℓ).continuousAt
    exact continuous_and_continuousAt_of_continuous_comp (hI ℓ) hf₀ hψ_mono hcomp_cont
  have hf₀_range : ∀ y ∈ Set.range φ, ContinuousAt f₀ y := by
    rintro _ ⟨z, rfl⟩
    let ℓ₀ : Fin k := ⟨0, hk_pos⟩
    simpa only [Function.update_eq_self] using (hslice_reg z ℓ₀).2 (z ℓ₀)
  refine ⟨hf_cont, hf₀_range, fun y hy ↦ (hf₀_range y hy).continuousWithinAt, ?_⟩
  exact continuous_subtype_of_isSeparatelyMono_of_isSeparatelyContinuous hI
    hφ_mono.isSeparatelyMono fun z ℓ ↦ (hslice_reg z ℓ).1

/-- Specialization of `continuous_of_genQuasiArithMean_comp_le` when $\varphi$ is separately
continuous (`IsSeparatelyContinuous`). -/
theorem continuous_of_genQuasiArithMean_comp_le_of_isSeparatelyContinuous
    {k : ℕ} (hk : 1 < k)
    {I₀ : Set ℝ} [Nonempty I₀] [I₀.OrdConnected] (hI₀ : IsOpen I₀)
    {I : Fin k → Set ℝ} [∀ j, Nonempty (I j)] [∀ j, (I j).OrdConnected]
    (hI : ∀ j, IsOpen (I j))
    {f₀ : I₀ → ℝ} (hf₀ : StrictMono f₀)
    {f : ∀ j, I j → ℝ} (hf : ∀ j, StrictMono (f j))
    {φ : (∀ j, I j) → I₀} (hφ_mono : IsSeparatelyStrictMono φ)
    (hφ_cont : IsSeparatelyContinuous φ)
    {n : ℕ} (hn : 1 < n)
    (hineq : ∀ x : Fin n → ∀ j, I j,
      genQuasiArithMean f₀ n (fun i ↦ φ (x i)) ≤
        φ (fun j ↦ genQuasiArithMean (f j) n (fun i ↦ x i j))) :
    (∀ j : Fin k, Continuous (f j)) ∧ (∀ y ∈ Set.range φ, ContinuousAt f₀ y) ∧
      ContinuousOn f₀ (Set.range φ) ∧ Continuous φ := by
  have : OrderTopology I₀ := orderTopology_of_ordConnected
  exact continuous_of_genQuasiArithMean_comp_le hk hI₀ hI hf₀ hf hφ_mono
    hφ_cont.isSeparatelyLowerSemicontinuous hn hineq

/-- Non-degenerate $k = 2$, $n = 2$ intended-domain witness on $(0, \infty)$ for
`continuous_of_genQuasiArithMean_comp_le`: taking $I_0 = I_1 = I_2 = (0, \infty)$,
$f_0 = f_1 = f_2 = \mathrm{id}_{(0, \infty)}$, and $\varphi = \text{`posSumMap 2`}$ satisfies all
joint hypotheses and conclusions of the automatic continuity theorem. -/
theorem continuous_of_genQuasiArithMean_comp_le_witness :
    let I₀ : Set ℝ := Set.Ioi 0
    let I : Fin 2 → Set ℝ := fun _ ↦ Set.Ioi 0
    let f₀ : I₀ → ℝ := Subtype.val
    let f : ∀ j, I j → ℝ := fun _ ↦ Subtype.val
    let φ : (∀ j, I j) → I₀ := posSumMap 2 zero_lt_two
    IsOpen I₀ ∧ (∀ j, IsOpen (I j)) ∧ StrictMono f₀ ∧ (∀ j, StrictMono (f j)) ∧
      IsSeparatelyStrictMono φ ∧ IsSeparatelyLowerSemicontinuous φ ∧
      (∀ x : Fin 2 → ∀ j, I j,
        genQuasiArithMean f₀ 2 (fun i ↦ φ (x i)) ≤
          φ (fun j ↦ genQuasiArithMean (f j) 2 (fun i ↦ x i j))) ∧
      (∀ j : Fin 2, Continuous (f j)) ∧ (∀ y ∈ Set.range φ, ContinuousAt f₀ y) ∧
      ContinuousOn f₀ (Set.range φ) ∧ Continuous φ := by
  let I₀ : Set ℝ := Set.Ioi 0
  let I : Fin 2 → Set ℝ := fun _ ↦ Set.Ioi 0
  let f₀ : I₀ → ℝ := Subtype.val
  let f : ∀ j, I j → ℝ := fun _ ↦ Subtype.val
  let φ : (∀ j, I j) → I₀ := posSumMap 2 zero_lt_two
  have : Nonempty I₀ := ⟨⟨1, zero_lt_one⟩⟩
  have hf₀ : StrictMono f₀ := fun _ _ h ↦ h
  have hf : ∀ j, StrictMono (f j) := fun _ _ _ h ↦ h
  have hφ_mono : IsSeparatelyStrictMono φ := isSeparatelyStrictMono_posSumMap zero_lt_two
  have hφ_lsc : IsSeparatelyLowerSemicontinuous φ :=
    (Continuous.isSeparatelyContinuous
      (continuous_posSumMap zero_lt_two)).isSeparatelyLowerSemicontinuous
  have hineq : ∀ x : Fin 2 → ∀ j, I j,
      genQuasiArithMean f₀ 2 (fun i ↦ φ (x i)) ≤
        φ (fun j ↦ genQuasiArithMean (f j) 2 (fun i ↦ x i j)) := by
    intro x
    rw [← Subtype.coe_le_coe]
    have hL : (genQuasiArithMean f₀ 2 (fun i ↦ φ (x i)) : ℝ) =
        (∑ i : Fin 2, ∑ j : Fin 2, (x i j : ℝ)) / (2 : ℝ) := by
      simpa only [f₀, φ, coe_posSumMap, Nat.cast_ofNat] using
        apply_genQuasiArithMean_of_continuous hf₀ continuous_subtype_val zero_lt_two
          (fun i ↦ φ (x i))
    have hR : (φ (fun j ↦ genQuasiArithMean (f j) 2 (fun i ↦ x i j)) : ℝ) =
        ∑ j : Fin 2, (∑ i : Fin 2, (x i j : ℝ)) / (2 : ℝ) := by
      rw [coe_posSumMap]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa only [f, Nat.cast_ofNat] using
        apply_genQuasiArithMean_of_continuous (hf j) continuous_subtype_val zero_lt_two
          (fun i ↦ x i j)
    rw [hL, hR]
    simp only [Fin.sum_univ_two]
    linarith
  obtain ⟨hc₁, hc₂, hc₃, hc₄⟩ := continuous_of_genQuasiArithMean_comp_le one_lt_two isOpen_Ioi
    (fun _ ↦ isOpen_Ioi) hf₀ hf hφ_mono hφ_lsc one_lt_two hineq
  exact ⟨isOpen_Ioi, fun _ ↦ isOpen_Ioi, hf₀, hf, hφ_mono, hφ_lsc, hineq, hc₁, hc₂, hc₃, hc₄⟩

end AutomaticContinuity

/-! ### 2. Sharpness Counterexamples -/

section Counterexamples

/-- The strictly increasing jump generator `Real.iooJumpGen` on $(-1, 1)$ is upper
semicontinuous. -/
theorem upperSemicontinuous_iooJumpGen : UpperSemicontinuous iooJumpGen := by
  intro x c hc
  classical
  rw [iooJumpGen_def] at hc
  split_ifs at hc with hx
  · have hopen : IsOpen {y : Set.Ioo (-1 : ℝ) 1 | (y : ℝ) < min 0 c} :=
      isOpen_Iio.preimage continuous_subtype_val
    filter_upwards [hopen.mem_nhds (lt_min hx hc)] with y (hy : (y : ℝ) < min 0 c)
    change iooJumpGen y < c
    rw [iooJumpGen_def]
    split_ifs with hy0
    · exact hy.trans_le (min_le_right 0 c)
    · exact absurd (hy.trans_le (min_le_left 0 c)) hy0
  · have hopen : IsOpen {y : Set.Ioo (-1 : ℝ) 1 | (y : ℝ) < c - 1} :=
      isOpen_Iio.preimage continuous_subtype_val
    have hx_mem : x ∈ {y : Set.Ioo (-1 : ℝ) 1 | (y : ℝ) < c - 1} :=
      show (x : ℝ) < c - 1 by linarith
    filter_upwards [hopen.mem_nhds hx_mem] with y (hy : (y : ℝ) < c - 1)
    change iooJumpGen y < c
    rw [iooJumpGen_def]
    split_ifs <;> linarith

/-- Because `Real.iooJumpGen` is strictly increasing and upper semicontinuous on $(-1, 1)$, every
$u \in \mathrm{conv}(\mathrm{range}(\text{`Real.iooJumpGen`}))$ satisfies
$u \le \text{`Real.iooJumpGen`}(\text{`Real.genInv`}\;\text{`Real.iooJumpGen`}\;u)$. -/
theorem le_iooJumpGen_genInv {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range iooJumpGen)) :
    u ≤ iooJumpGen (genInv iooJumpGen u) := by
  have hlb : IsLocallyBoundedOn iooJumpGen univ :=
    Monotone.isLocallyBoundedOn_univ isOpen_Ioo strictMono_iooJumpGen.monotone
  have husc : uscEnvelope univ iooJumpGen (genInv iooJumpGen u) =
      iooJumpGen (genInv iooJumpGen u) :=
    (upperSemicontinuousAt_iff_uscEnvelope_univ_eq hlb).mp
      (upperSemicontinuous_iooJumpGen (genInv iooJumpGen u))
  exact husc ▸ le_uscEnvelope_genInv isOpen_Ioo strictMono_iooJumpGen hu

/-- Sharpness of $1 < k$ in `continuous_of_genQuasiArithMean_comp_le`: for $k = 1$ and any
$n \in \mathbb{N}$, taking $I_0 = I_1 = (-1, 1)$, $f_0 = f_1 = \text{`Real.iooJumpGen`}$, and
$\varphi(x) = x_0$ satisfies all other hypotheses (with continuous $\varphi$), yet $f_1$ is
discontinuous and $f_0$ is not continuous on $\mathrm{range}(\varphi)$. -/
theorem thm_cont_k_eq_one_counterexample (n : ℕ) :
    let I₀ : Set ℝ := Set.Ioo (-1) 1
    let I : Fin 1 → Set ℝ := fun _ ↦ Set.Ioo (-1) 1
    let f₀ : I₀ → ℝ := iooJumpGen
    let f : ∀ j, I j → ℝ := fun _ ↦ iooJumpGen
    let φ : (∀ j, I j) → I₀ := fun x ↦ x 0
    IsOpen I₀ ∧ (∀ j, IsOpen (I j)) ∧ StrictMono f₀ ∧ (∀ j, StrictMono (f j)) ∧
      IsSeparatelyStrictMono φ ∧ Continuous φ ∧
      (∀ x : Fin n → ∀ j, I j,
        genQuasiArithMean f₀ n (fun i ↦ φ (x i)) ≤
          φ (fun j ↦ genQuasiArithMean (f j) n (fun i ↦ x i j))) ∧
      ¬ Continuous (f 0) ∧ ¬ ContinuousOn f₀ (Set.range φ) := by
  refine ⟨isOpen_Ioo, fun _ ↦ isOpen_Ioo, strictMono_iooJumpGen, fun _ ↦ strictMono_iooJumpGen,
    ?_, continuous_apply 0, fun _ ↦ le_rfl,
    fun hc ↦ not_continuousAt_iooJumpGen_zero hc.continuousAt, ?_⟩
  · intro x y j _ hlt
    fin_cases j
    exact hlt
  · intro hcont_on
    have hrange : Set.range (fun x : (∀ _ : Fin 1, Set.Ioo (-1 : ℝ) 1) ↦ x 0) = Set.univ :=
      Set.eq_univ_of_forall fun y ↦ ⟨fun _ ↦ y, rfl⟩
    rw [hrange, continuousOn_univ] at hcont_on
    exact not_continuousAt_iooJumpGen_zero hcont_on.continuousAt

/-- Sharpness of separate lower semicontinuity of $\varphi$ in
`continuous_of_genQuasiArithMean_comp_le`: for $k = 2$ and any $n > 0$, taking
$I_0 = \mathbb{R}$, $I_1 = I_2 = (-1, 1)$, $f_0 = \mathrm{id}$,
$f_1 = f_2 = \text{`Real.iooJumpGen`}$, and $\varphi(x_0, x_1) = f_1(x_0) + f_2(x_1)$ gives a
separately strictly monotone, upper semicontinuous operation satisfying the $n$-variable mean
inequality while $f_1$, $f_2$, and $\varphi$ are all discontinuous. -/
theorem thm_cont_discontinuous_phi_counterexample {n : ℕ} (hn : 0 < n) :
    let I₀ : Set ℝ := Set.univ
    let I : Fin 2 → Set ℝ := fun _ ↦ Set.Ioo (-1) 1
    let f₀ : I₀ → ℝ := Subtype.val
    let f : ∀ j, I j → ℝ := fun _ ↦ iooJumpGen
    let φ : (∀ j, I j) → I₀ := fun x ↦ ⟨iooJumpGen (x 0) + iooJumpGen (x 1), trivial⟩
    IsOpen I₀ ∧ (∀ j, IsOpen (I j)) ∧ StrictMono f₀ ∧ (∀ j, StrictMono (f j)) ∧
      IsSeparatelyStrictMono φ ∧ UpperSemicontinuous φ ∧
      (∀ x : Fin n → ∀ j, I j,
        genQuasiArithMean f₀ n (fun i ↦ φ (x i)) ≤
          φ (fun j ↦ genQuasiArithMean (f j) n (fun i ↦ x i j))) ∧
      ¬ Continuous (f 0) ∧ ¬ Continuous (f 1) ∧ ¬ Continuous φ := by
  let I₀ : Set ℝ := Set.univ
  let I : Fin 2 → Set ℝ := fun _ ↦ Set.Ioo (-1) 1
  let f₀ : I₀ → ℝ := Subtype.val
  let f : ∀ j, I j → ℝ := fun _ ↦ iooJumpGen
  let φ : (∀ j, I j) → I₀ := fun x ↦ ⟨iooJumpGen (x 0) + iooJumpGen (x 1), trivial⟩
  have hf₀ : StrictMono f₀ := fun _ _ h ↦ h
  refine ⟨isOpen_univ, fun _ ↦ isOpen_Ioo, hf₀, fun _ ↦ strictMono_iooJumpGen, ?_, ?_, ?_,
    fun hc ↦ not_continuousAt_iooJumpGen_zero hc.continuousAt,
    fun hc ↦ not_continuousAt_iooJumpGen_zero hc.continuousAt, ?_⟩
  · intro x y j hne hlt
    change iooJumpGen (x 0) + iooJumpGen (x 1) < iooJumpGen (y 0) + iooJumpGen (y 1)
    fin_cases j
    · have h1 : x 1 = y 1 := hne 1 (by decide)
      have h0 : iooJumpGen (x 0) < iooJumpGen (y 0) := strictMono_iooJumpGen hlt
      rw [h1]
      linarith
    · have h0 : x 0 = y 0 := hne 0 (by decide)
      have h1 : iooJumpGen (x 1) < iooJumpGen (y 1) := strictMono_iooJumpGen hlt
      rw [h0]
      linarith
  · have husc_sum : UpperSemicontinuous fun x : (∀ j, I j) ↦
        iooJumpGen (x 0) + iooJumpGen (x 1) :=
      (upperSemicontinuous_iooJumpGen.comp (continuous_apply 0)).add
        (upperSemicontinuous_iooJumpGen.comp (continuous_apply 1))
    intro x y hy
    exact husc_sum x (y : ℝ) hy
  · intro x
    rw [← Subtype.coe_le_coe]
    have hmean₀ : (genQuasiArithMean f₀ n (fun i ↦ φ (x i)) : ℝ) =
        (∑ i : Fin n, (iooJumpGen (x i 0) + iooJumpGen (x i 1))) / (n : ℝ) :=
      apply_genQuasiArithMean_of_continuous hf₀ continuous_subtype_val hn fun i ↦ φ (x i)
    rw [hmean₀, Finset.sum_add_distrib, add_div]
    change (∑ i : Fin n, iooJumpGen (x i 0)) / (n : ℝ) +
        (∑ i : Fin n, iooJumpGen (x i 1)) / (n : ℝ) ≤
      iooJumpGen (genQuasiArithMean iooJumpGen n (fun i ↦ x i 0)) +
        iooJumpGen (genQuasiArithMean iooJumpGen n (fun i ↦ x i 1))
    rw [genQuasiArithMean_def, genQuasiArithMean_def]
    exact add_le_add
      (le_iooJumpGen_genInv (avg_mem_convexHull_range iooJumpGen hn fun i ↦ x i 0))
      (le_iooJumpGen_genInv (avg_mem_convexHull_range iooJumpGen hn fun i ↦ x i 1))
  · intro hφ_cont
    let z : ∀ j, I j := fun _ ↦ ⟨0, show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num⟩
    have hslice : Continuous fun t : Set.Ioo (-1 : ℝ) 1 ↦
        (φ (Function.update z 0 t) : ℝ) - iooJumpGen (z 1) :=
      (continuous_subtype_val.comp (Continuous.isSeparatelyContinuous hφ_cont z 0)).sub
        continuous_const
    have hioo : Continuous iooJumpGen := hslice.congr fun t ↦ by simp [φ]
    exact not_continuousAt_iooJumpGen_zero hioo.continuousAt

end Counterexamples

end Papers.arxiv_2511_05411
