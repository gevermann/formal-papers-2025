module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "Diophantine approximation of
   multiple zeta-star values", arXiv:2503.23286, https://arxiv.org/abs/2503.23286. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2503_23286.IndexOrder

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Twisted Hurwitz-Star Series Evaluations and Weight-Grouped Multiple Zeta-Star Bounds

This module formalizes, under standard Lean axioms, Section 5 (Lemma `\label{111}`, the
iterated-derivative Leibniz expansion, and the proof of Theorem `\label{m}`) together with the
statement of Theorem `\label{m}` from Section 1 of Jiangtao Li, *Diophantine approximation of
multiple zeta-star values*
(`Diophantine_approximation_of_multiple_zeta-star_values.tex`,
`arXiv:2503.23286`).

## Main declarations

- `Papers.arxiv_2503_23286.hasSum_twistedHurwitzStar_unit`,
  `Papers.arxiv_2503_23286.summable_twistedHurwitzStar_unit`,
  `Papers.arxiv_2503_23286.tsum_twistedHurwitzStar_unit`: Lemma `\label{111}` evaluating the
  unit twisted Hurwitz-star multiple series to $\frac{1}{u}$ for $u > 0$ and $r \ge 1$.
- `Papers.arxiv_2503_23286.posCompositionFinset`,
  `Papers.arxiv_2503_23286.iteratedDeriv_one_div_const_add`,
  `Papers.arxiv_2503_23286.iteratedDeriv_prod_one_div_const_add`: positive compositions of
  weight $K$ and the iterated-derivative Leibniz expansion (`lines 1188–1193`).
- `Papers.arxiv_2503_23286.summable_twistedHurwitzStar`,
  `Papers.arxiv_2503_23286.sum_posCompositionFinset_twistedHurwitzStar`: Theorem `\label{m}`(i)
  evaluating the weight-$K$ sum of twisted Hurwitz-star series to $\frac{1}{u^{K - r}}$.
- `Papers.arxiv_2503_23286.posAdmissibleFinset`,
  `Papers.arxiv_2503_23286.admissibleIndexFinset`,
  `Papers.arxiv_2503_23286.sum_posAdmissibleFinset_unsignedZetaStarFrom_lt`,
  `Papers.arxiv_2503_23286.sum_admissibleIndexFinset_unsignedZetaStarFrom_lt`:
  Theorem `\label{m}`(ii) proving the strict weight-$K$ tail bound $< \frac{1}{(m - 1)^{K - r}}$.

## Source correspondence

- **Lemma `\label{111}` (`lines 1165–1184`)**: `hasSum_twistedHurwitzStar_unit`,
  `summable_twistedHurwitzStar_unit`, `tsum_twistedHurwitzStar_unit`.
- **Iterated derivative expansion (`lines 1188–1193`)**: `iteratedDeriv_one_div_const_add`,
  `iteratedDeriv_prod_one_div_const_add`.
- **Theorem `\label{m}`(i) (`lines 188–191, 1194–1198`)**: `posCompositionFinset`,
  `summable_twistedHurwitzStar`, `sum_posCompositionFinset_twistedHurwitzStar`.
- **Theorem `\label{m}`(ii) (`lines 192–196, 1198`)**: `posAdmissibleFinset`,
  `admissibleIndexFinset`, `sum_posAdmissibleFinset_unsignedZetaStarFrom_lt`,
  `sum_admissibleIndexFinset_unsignedZetaStarFrom_lt`.

## Formalization Notes

None for Section 5.
-/

public section

namespace Papers.arxiv_2503_23286

open Filter Finset
open scoped Topology

/-! ### Lemma `\label{111}`: Twisted Hurwitz-Star Unit Series -/

section TwistedUnitSeries

private def antitoneHeadDiffEquiv {r : ℕ} (hr : 1 ≤ r) :
    {n : Fin (r + 1) → ℕ // Antitone n} ≃ {m : Fin r → ℕ // Antitone m} × ℕ where
  toFun n := (⟨fun i ↦ n.1 i.succ, fun _ _ hij ↦ n.2 (Fin.succ_le_succ_iff.mpr hij)⟩,
    n.1 0 - n.1 (Fin.succ ⟨0, hr⟩))
  invFun p := ⟨Fin.cons (p.1.1 ⟨0, hr⟩ + p.2) p.1.1, fun i₁ i₂ ↦ by
    refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) i₂ <;> intro hi
    · exact le_rfl
    · simp only [Fin.cons_zero, Fin.cons_succ]
      exact le_trans (p.1.2 (Fin.mk_le_mk.mpr (Nat.zero_le j₂.1))) (Nat.le_add_right _ _)
    · exact (not_le_of_gt (Fin.succ_pos j₁) hi).elim
    · simp only [Fin.cons_succ]; exact p.1.2 (Fin.succ_le_succ_iff.mp hi)⟩
  left_inv n := Subtype.ext (funext fun i ↦ Fin.cases
    (by simp only [Fin.cons_zero]; exact Nat.add_sub_of_le (n.2 (Fin.zero_le _))) (fun _ ↦ rfl) i)
  right_inv _ := Prod.ext rfl
    (by simp only [Fin.cons_zero, Fin.cons_succ, Nat.add_sub_cancel_left])

@[simp] private lemma antitoneHeadDiffEquiv_symm_zero {r : ℕ} (hr : 1 ≤ r)
    (p : {m : Fin r → ℕ // Antitone m} × ℕ) :
    ((antitoneHeadDiffEquiv hr).symm p).1 0 = p.1.1 ⟨0, hr⟩ + p.2 := rfl

@[simp] private lemma antitoneHeadDiffEquiv_symm_succ {r : ℕ} (hr : 1 ≤ r)
    (p : {m : Fin r → ℕ // Antitone m} × ℕ) (i : Fin r) :
    ((antitoneHeadDiffEquiv hr).symm p).1 i.succ = p.1.1 i := rfl

/-- **Lemma `\label{111}`** (`HasSum` form): for $u > 0$ and $r \ge 1$, the twisted Hurwitz-star
unit series over antitone $r$-tuples converges to $\frac{1}{u}$. -/
theorem hasSum_twistedHurwitzStar_unit {u : ℝ} (hu : 0 < u) {r : ℕ} (hr : 1 ≤ r) :
    HasSum (fun n : {n : Fin r → ℕ // Antitone n} ↦
      1 / (((n.1 ⟨0, hr⟩ + 1 : ℝ) + u - 1) * ∏ i : Fin r, ((n.1 i + 1 : ℝ) + u))) (1 / u) := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [← MultipleZeta.antitoneFinOneEquiv.symm.hasSum_iff]
    refine (hasSum_one_div_add_mul_add_one hu).congr_fun fun k ↦ ?_
    rw [Fin.eq_zero ⟨0, _⟩]
    simp only [Function.comp_def, MultipleZeta.antitoneFinOneEquiv_symm_apply, Fin.prod_univ_one]
    ring
  | succ r hr ih =>
    let e := antitoneHeadDiffEquiv hr
    rw [← e.symm.hasSum_iff]
    let g : {m : Fin r → ℕ // Antitone m} × ℕ → ℝ := fun p ↦
      (1 / ∏ i : Fin r, ((p.1.1 i + 1 : ℝ) + u)) *
        (1 / (((p.2 : ℝ) + ((p.1.1 ⟨0, hr⟩ : ℝ) + u)) *
          ((p.2 : ℝ) + ((p.1.1 ⟨0, hr⟩ : ℝ) + u) + 1)))
    have hg_eq : ((fun n : {n : Fin (r + 1) → ℕ // Antitone n} ↦
        1 / (((n.1 ⟨0, Nat.le_add_left 1 r⟩ + 1 : ℝ) + u - 1) *
          ∏ i : Fin (r + 1), ((n.1 i + 1 : ℝ) + u))) ∘ e.symm) = g := by
      funext ⟨m, k⟩
      have h0 : (⟨0, Nat.le_add_left 1 r⟩ : Fin (r + 1)) = 0 := rfl
      simp only [Function.comp_def, h0, Fin.prod_univ_succ, e, antitoneHeadDiffEquiv_symm_zero,
        antitoneHeadDiffEquiv_symm_succ, g, Nat.cast_add, one_div_mul_one_div]
      congr 1; ring
    rw [hg_eq]
    have h_inner : ∀ m : {m : Fin r → ℕ // Antitone m}, HasSum (fun k : ℕ ↦ g (m, k))
        (1 / (((m.1 ⟨0, hr⟩ + 1 : ℝ) + u - 1) * ∏ i : Fin r, ((m.1 i + 1 : ℝ) + u))) := fun m ↦ by
      have hx : 0 < (m.1 ⟨0, hr⟩ : ℝ) + u := by positivity
      have hm := (hasSum_one_div_add_mul_add_one hx).mul_left
        (1 / ∏ i : Fin r, ((m.1 i + 1 : ℝ) + u))
      have heq : (1 / ∏ i : Fin r, ((m.1 i + 1 : ℝ) + u)) * (1 / ((m.1 ⟨0, hr⟩ : ℝ) + u)) =
          1 / (((m.1 ⟨0, hr⟩ + 1 : ℝ) + u - 1) * ∏ i : Fin r, ((m.1 i + 1 : ℝ) + u)) := by
        rw [one_div_mul_one_div]; congr 1; ring
      exact heq ▸ hm
    have hg_nn : 0 ≤ g := fun ⟨_, _⟩ ↦ by dsimp only [g]; positivity
    have hg_sum : Summable g := (summable_prod_of_nonneg hg_nn).mpr
      ⟨fun m ↦ (h_inner m).summable, ih.summable.congr fun m ↦ ((h_inner m).tsum_eq).symm⟩
    rw [hg_sum.hasSum_iff, hg_sum.tsum_prod' fun m ↦ (h_inner m).summable]
    exact (tsum_congr fun m ↦ (h_inner m).tsum_eq).trans ih.tsum_eq

/-- Summability of the twisted Hurwitz-star unit series in Lemma `\label{111}`. -/
theorem summable_twistedHurwitzStar_unit {u : ℝ} (hu : 0 < u) {r : ℕ} (hr : 1 ≤ r) :
    Summable (fun n : {n : Fin r → ℕ // Antitone n} ↦
      1 / (((n.1 ⟨0, hr⟩ + 1 : ℝ) + u - 1) * ∏ i : Fin r, ((n.1 i + 1 : ℝ) + u))) :=
  (hasSum_twistedHurwitzStar_unit hu hr).summable

/-- **Lemma `\label{111}`**: for $u > 0$ and $r \ge 1$,
$$\sum_{n_1 \ge n_2 \ge \cdots \ge n_r \ge 1}
  \frac{1}{(n_1 + u - 1)(n_1 + u)(n_2 + u) \cdots (n_r + u)} = \frac{1}{u}.$$ -/
theorem tsum_twistedHurwitzStar_unit {u : ℝ} (hu : 0 < u) {r : ℕ} (hr : 1 ≤ r) :
    (∑' n : {n : Fin r → ℕ // Antitone n},
      1 / (((n.1 ⟨0, hr⟩ + 1 : ℝ) + u - 1) * ∏ i : Fin r, ((n.1 i + 1 : ℝ) + u))) = 1 / u :=
  (hasSum_twistedHurwitzStar_unit hu hr).tsum_eq

end TwistedUnitSeries

/-! ### Positive Compositions, Iterated Derivatives, and Theorem `\label{m}`(i) -/

section CompositionsAndTheoremMI

/-- The finite set of positive integer $m$-tuples $(k_1, \dots, k_m)$ summing to $K$. -/
def posCompositionFinset (m K : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 K).filter fun k ↦ ∑ i, k i = K

/-- Explicit definition of `posCompositionFinset`. -/
theorem posCompositionFinset_def (m K : ℕ) :
    posCompositionFinset m K =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 K).filter fun k ↦ ∑ i, k i = K := by
  unfold posCompositionFinset; rfl

/-- Membership characterization for `posCompositionFinset`. -/
@[simp, grind =]
theorem mem_posCompositionFinset_iff {m K : ℕ} {k : Fin m → ℕ} :
    k ∈ posCompositionFinset m K ↔ (∀ i, 1 ≤ k i) ∧ ∑ i, k i = K := by
  simp only [posCompositionFinset, mem_filter, Fintype.mem_piFinset, mem_Icc]
  refine ⟨fun ⟨hk, hs⟩ ↦ ⟨fun i ↦ (hk i).1, hs⟩, fun ⟨hk, hs⟩ ↦ ⟨fun i ↦ ⟨hk i, ?_⟩, hs⟩⟩
  exact hs ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- For $m \ge 1$ and $K \ge m$, `posCompositionFinset m K` is nonempty. -/
theorem posCompositionFinset_nonempty {m K : ℕ} (hm : 1 ≤ m) (hK : m ≤ K) :
    (posCompositionFinset m K).Nonempty := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  refine ⟨Fin.cons (α := fun _ ↦ ℕ) (K - m') (fun _ ↦ 1), mem_posCompositionFinset_iff.mpr ?_⟩
  refine ⟨fun i ↦ Fin.cases (by simp only [Fin.cons_zero]; omega) (fun _ ↦ le_rfl) i, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  omega

private lemma exists_mem_posCompositionFinset_pred {m K : ℕ} {k : Fin (m + 2) → ℕ}
    (hk : k ∈ posCompositionFinset (m + 2) K) :
    ∃ k' ∈ posCompositionFinset (m + 1) (K - 1), ∃ a ∈ Finset.Icc 1 (k' 0),
      Fin.cons (α := fun _ ↦ ℕ) a
        (Fin.cons (α := fun _ ↦ ℕ) (k' 0 + 1 - a) (fun i ↦ k' i.succ)) = k := by
  rcases mem_posCompositionFinset_iff.mp hk with ⟨hk1, hksum⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hksum
  have hk0 := hk1 0; have hk_one := hk1 (Fin.succ 0)
  let k' : Fin (m + 1) → ℕ :=
    Fin.cons (α := fun _ ↦ ℕ) (k 0 + k (Fin.succ 0) - 1) (fun i ↦ k i.succ.succ)
  refine ⟨k', mem_posCompositionFinset_iff.mpr ?_, k 0, ?_, ?_⟩
  · refine ⟨fun i ↦ Fin.cases (by simp only [k', Fin.cons_zero]; omega)
      (fun i' ↦ hk1 i'.succ.succ) i, ?_⟩
    rw [Fin.sum_univ_succ]; simp only [k', Fin.cons_zero, Fin.cons_succ]; omega
  · simp only [Finset.mem_Icc, k', Fin.cons_zero]; omega
  · exact funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.cases
      (by simp only [k', Fin.cons_succ, Fin.cons_zero]; omega) (fun _ ↦ rfl) j) i

private lemma sum_posCompositionFinset_succ_succ {α : Type*} [AddCommMonoid α] {m K : ℕ}
    (hK : 1 ≤ K) (f : (Fin (m + 2) → ℕ) → α) :
    (∑ k ∈ posCompositionFinset (m + 2) K, f k) =
      ∑ k' ∈ posCompositionFinset (m + 1) (K - 1),
        ∑ a ∈ Finset.Icc 1 (k' 0),
          f (Fin.cons (α := fun _ ↦ ℕ) a
            (Fin.cons (α := fun _ ↦ ℕ) (k' 0 + 1 - a) (fun i ↦ k' i.succ))) := by
  let ψ : (Σ _ : Fin (m + 1) → ℕ, ℕ) → (Fin (m + 2) → ℕ) := fun p ↦
    Fin.cons (α := fun _ ↦ ℕ) p.2
      (Fin.cons (α := fun _ ↦ ℕ) (p.1 0 + 1 - p.2) (fun i ↦ p.1 i.succ))
  rw [← Finset.sum_sigma (s := posCompositionFinset (m + 1) (K - 1))
    (t := fun k' ↦ Finset.Icc 1 (k' 0)) (f := fun p ↦ f (ψ p))]
  symm
  refine Finset.sum_bij (fun p _ ↦ ψ p) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨k', a⟩ hp
    simp only [Finset.mem_sigma, mem_posCompositionFinset_iff, Finset.mem_Icc] at hp ⊢
    rcases hp with ⟨⟨hk'1, hk'sum⟩, ha1, ha2⟩
    refine ⟨fun i ↦ Fin.cases ha1 (fun j ↦ Fin.cases
      (by simp only [ψ, Fin.cons_succ, Fin.cons_zero]; omega) (fun i' ↦ hk'1 i'.succ) j) i, ?_⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp only [ψ, Fin.cons_zero, Fin.cons_succ]
    rw [Fin.sum_univ_succ] at hk'sum; omega
  · rintro ⟨k₁, a₁⟩ hp₁ ⟨k₂, a₂⟩ hp₂ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
    have ha : a₁ = a₂ := congrFun h 0; subst ha
    refine congrArg (fun x ↦ (⟨x, a₁⟩ : Σ _ : Fin (m + 1) → ℕ, ℕ)) (funext fun i ↦ ?_)
    refine Fin.cases ?_
      (fun i' ↦ by simpa only [ψ, Fin.cons_succ] using congrFun h i'.succ.succ) i
    have h1 := congrFun h (Fin.succ 0); simp only [ψ, Fin.cons_succ, Fin.cons_zero] at h1
    have := hp₁.2.2; have := hp₂.2.2; omega
  · intro k hk
    obtain ⟨k', hk', a, ha, heq⟩ := exists_mem_posCompositionFinset_pred hk
    exact ⟨⟨k', a⟩, Finset.mem_sigma.mpr ⟨hk', ha⟩, heq⟩

/-- One-dimensional iterated derivative formula for shifted reciprocals (`lines 1191–1192`):
$\left(\frac{d}{du}\right)^d \frac{1}{x + u} = \frac{(-1)^d \, d!}{(x + u)^{d + 1}}$ whenever
$x + u \ne 0$. -/
theorem iteratedDeriv_one_div_const_add (d : ℕ) {x u : ℝ} (hxu : x + u ≠ 0) :
    iteratedDeriv d (fun t ↦ 1 / (x + t)) u =
      (-1 : ℝ) ^ d * (d.factorial : ℝ) / (x + u) ^ (d + 1) := by
  have hfun : (fun t : ℝ ↦ 1 / (x + t)) = fun t : ℝ ↦ (x + t)⁻¹ := funext fun _ ↦ one_div _
  have hshift := congrFun (iteratedDeriv_comp_const_add d (Inv.inv : ℝ → ℝ) x) u
  rw [hfun, hshift, iteratedDeriv_eq_iterate, iter_deriv_inv]
  simp only [zpow_sub₀ hxu, zpow_neg_one, zpow_natCast]
  field_simp [hxu]; ring

/-- Iterated-derivative Leibniz expansion for a finite product of shifted reciprocals
(`lines 1190–1193`): for $c : \mathrm{Fin}\,m \to \mathbb{R}$ with $c_i + u \ne 0$,
$$\left(\frac{d}{du}\right)^d \prod_{i=0}^{m-1} \frac{1}{c_i + u}
  = (-1)^d \, d! \sum_{\substack{k_0 + \cdots + k_{m-1} = d + m \\ k_i \ge 1}}
    \prod_{i=0}^{m-1} \frac{1}{(c_i + u)^{k_i}}.$$ -/
theorem iteratedDeriv_prod_one_div_const_add {m : ℕ} (d : ℕ) {c : Fin m → ℝ} {u : ℝ}
    (hc : ∀ i, c i + u ≠ 0) :
    iteratedDeriv d (fun t ↦ ∏ i : Fin m, (1 / (c i + t))) u =
      (-1 : ℝ) ^ d * (d.factorial : ℝ) *
        ∑ k ∈ posCompositionFinset m (d + m), ∏ i : Fin m, (1 / (c i + u) ^ k i) := by
  induction m generalizing d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.add_zero]
    cases d with
    | zero =>
      have huniq : posCompositionFinset 0 0 = {Fin.elim0} := by
        ext k; simp only [mem_posCompositionFinset_iff, Finset.univ_eq_empty, Finset.sum_empty,
          and_true, Finset.mem_singleton]
        exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ i ↦ i.elim0⟩
      rw [huniq]; simp
    | succ d =>
      have hemp : posCompositionFinset 0 (d + 1) = ∅ := by ext k; simp
      rw [hemp, iteratedDeriv_const]; simp
  | succ m ih =>
    have hfun : (fun t ↦ ∏ i : Fin (m + 1), (1 / (c i + t))) =
        (fun t ↦ 1 / (c 0 + t)) * (fun t ↦ ∏ i : Fin m, (1 / (c i.succ + t))) :=
      funext fun _ ↦ Fin.prod_univ_succ _
    have hf_cd : ContDiffWithinAt ℝ d (fun t ↦ 1 / (c 0 + t)) Set.univ u := by
      have h0 := hc 0; fun_prop (disch := exact h0)
    have hg_cd : ContDiffWithinAt ℝ d (fun t ↦ ∏ i : Fin m, (1 / (c i.succ + t))) Set.univ u :=
      contDiffWithinAt_prod fun i _ ↦ by have hi := hc i.succ; fun_prop (disch := exact hi)
    rw [hfun, ← iteratedDerivWithin_univ,
      iteratedDerivWithin_mul (Set.mem_univ u) uniqueDiffOn_univ hf_cd hg_cd]
    simp only [iteratedDerivWithin_univ]
    have hbij : (∑ k ∈ posCompositionFinset (m + 1) (d + (m + 1)),
          ∏ i : Fin (m + 1), (1 / (c i + u) ^ k i)) =
        ∑ p ∈ (Finset.range (d + 1)).sigma (fun j ↦ posCompositionFinset m (d - j + m)),
          (1 / (c 0 + u) ^ (p.1 + 1)) * ∏ i : Fin m, (1 / (c i.succ + u) ^ p.2 i) := by
      symm
      refine Finset.sum_bij (fun p _ ↦ Fin.cons (α := fun _ ↦ ℕ) (p.1 + 1) p.2) ?_ ?_ ?_ ?_
      · rintro ⟨j, k'⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, mem_posCompositionFinset_iff] at hp ⊢
        refine ⟨fun i ↦ Fin.cases (by simp) (fun i' ↦ hp.2.1 i') i, ?_⟩
        rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, hp.2.2]; omega
      · rintro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ h
        have h0 := congrFun h 0; simp only [Fin.cons_zero] at h0
        have hj : j₁ = j₂ := by omega
        subst hj
        exact Sigma.ext rfl (heq_of_eq (funext fun i ↦ by
          simpa only [Fin.cons_succ] using congrFun h i.succ))
      · intro k hk
        rcases mem_posCompositionFinset_iff.mp hk with ⟨hk1, hksum⟩
        rw [Fin.sum_univ_succ] at hksum
        have htail : m ≤ ∑ i : Fin m, k i.succ := by
          simpa using Finset.sum_le_sum (s := Finset.univ) fun (i : Fin m) _ ↦ hk1 i.succ
        have hk0 := hk1 0
        refine ⟨⟨k 0 - 1, fun i ↦ k i.succ⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range, mem_posCompositionFinset_iff]
          exact ⟨by omega, fun i ↦ hk1 i.succ, by omega⟩
        · exact funext fun i ↦ Fin.cases (by simp only [Fin.cons_zero]; omega) (fun _ ↦ rfl) i
      · rintro ⟨j, k'⟩ _; rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hbij, Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [iteratedDeriv_one_div_const_add j (hc 0), ih (d - j) (fun i : Fin m ↦ hc i.succ)]
    have hch : (d.choose j : ℝ) * (j.factorial : ℝ) * ((d - j).factorial : ℝ) =
        (d.factorial : ℝ) := mod_cast Nat.choose_mul_factorial_mul_factorial hjd
    have hsgn : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (d - j) = (-1 : ℝ) ^ d := by
      rw [← pow_add, Nat.add_sub_of_le hjd]
    calc (d.choose j : ℝ) * ((-1 : ℝ) ^ j * (j.factorial : ℝ) / (c 0 + u) ^ (j + 1)) *
          ((-1 : ℝ) ^ (d - j) * ((d - j).factorial : ℝ) *
            ∑ k' ∈ posCompositionFinset m (d - j + m), ∏ i : Fin m, (1 / (c i.succ + u) ^ k' i))
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (d - j)) *
            ((d.choose j : ℝ) * (j.factorial : ℝ) * ((d - j).factorial : ℝ)) *
            ((1 / (c 0 + u) ^ (j + 1)) * ∑ k' ∈ posCompositionFinset m (d - j + m),
              ∏ i : Fin m, (1 / (c i.succ + u) ^ k' i)) := by ring
      _ = (-1 : ℝ) ^ d * (d.factorial : ℝ) * ∑ k' ∈ posCompositionFinset m (d - j + m),
            (1 / (c 0 + u) ^ (j + 1)) * ∏ i : Fin m, (1 / (c i.succ + u) ^ k' i) := by
        rw [hsgn, hch, Finset.mul_sum, Finset.mul_sum]

private lemma sum_Icc_one_div_pow_mul_add_one_pow (M : ℕ) {x : ℝ} (hx : x ≠ 0) (hx1 : x + 1 ≠ 0) :
    (∑ a ∈ Finset.Icc 1 M, 1 / (x ^ a * (x + 1) ^ (M + 1 - a))) =
      1 / x ^ M - 1 / (x + 1) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M)]
    have hfactor : (∑ a ∈ Finset.Icc 1 M, 1 / (x ^ a * (x + 1) ^ (M + 2 - a))) =
        (1 / (x + 1)) * ∑ a ∈ Finset.Icc 1 M, 1 / (x ^ a * (x + 1) ^ (M + 1 - a)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [show M + 2 - a = (M + 1 - a) + 1 by rw [Finset.mem_Icc] at ha; omega, pow_succ,
        one_div_mul_one_div]
      congr 1; ring
    rw [hfactor, ih]; simp only [Nat.add_sub_cancel_left, pow_succ]; field_simp [hx, hx1]; ring

private lemma summable_and_sum_Icc_tsum_one_div {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    (∀ a ∈ Finset.Icc 1 M,
      Summable (fun j : ℕ ↦ 1 / (((j : ℝ) + x) ^ a * ((j : ℝ) + x + 1) ^ (M + 1 - a)))) ∧
    (∑ a ∈ Finset.Icc 1 M,
      ∑' j : ℕ, 1 / (((j : ℝ) + x) ^ a * ((j : ℝ) + x + 1) ^ (M + 1 - a))) = 1 / x ^ M := by
  let term : ℕ → ℕ → ℝ := fun a j ↦ 1 / (((j : ℝ) + x) ^ a * ((j : ℝ) + x + 1) ^ (M + 1 - a))
  let S : ℕ → ℝ := fun j ↦ ∑ a ∈ Finset.Icc 1 M, term a j
  have hnn : ∀ a j, 0 ≤ term a j := fun _ _ ↦ by dsimp only [term]; positivity
  have hpart : ∀ N : ℕ, (∑ j ∈ Finset.range N, S j) = 1 / x ^ M - 1 / ((N : ℝ) + x) ^ M := by
    intro N
    have hS : ∀ j : ℕ, S j = 1 / ((j : ℝ) + x) ^ M - 1 / (((j + 1 : ℕ) : ℝ) + x) ^ M := fun j ↦ by
      simpa only [S, term, Nat.cast_add, Nat.cast_one, add_right_comm _ (1 : ℝ) x] using
        sum_Icc_one_div_pow_mul_add_one_pow M (by positivity) (by positivity)
    simp_rw [hS]; rw [Finset.sum_range_sub' (fun j : ℕ ↦ 1 / ((j : ℝ) + x) ^ M) N]; simp
  have hS_sum : Summable S := summable_of_sum_range_le (c := 1 / x ^ M)
    (fun j ↦ Finset.sum_nonneg fun a _ ↦ hnn a j) fun N ↦ by
      rw [hpart N]; have : 0 ≤ 1 / ((N : ℝ) + x) ^ M := by positivity
      linarith
  have hS_has : HasSum S (1 / x ^ M) := by
    rw [hS_sum.hasSum_iff_tendsto_nat]; simp_rw [hpart]
    have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + x) ^ M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : M ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using tendsto_const_nhds.sub hlim
  have ht_sum : ∀ a ∈ Finset.Icc 1 M, Summable (term a) := fun a ha ↦
    hS_sum.of_nonneg_of_le (hnn a) fun j ↦ Finset.single_le_sum (fun b _ ↦ hnn b j) ha
  exact ⟨ht_sum, (hasSum_sum fun a ha ↦ (ht_sum a ha).hasSum).unique hS_has⟩

private noncomputable abbrev twTerm (u : ℝ) {r : ℕ} (hr : 1 ≤ r) (k : Fin (r + 1) → ℕ)
    (n : {n : Fin r → ℕ // Antitone n}) : ℝ :=
  (1 / (((n.1 ⟨0, hr⟩ + 1 : ℝ) + u - 1) ^ k 0)) *
    ∏ i : Fin r, (1 / (((n.1 i + 1 : ℝ) + u) ^ k i.succ))

private lemma summable_and_sum_posCompositionFinset_aux {u : ℝ} (hu : 0 < u) {r : ℕ}
    (hr : 1 ≤ r) :
    ∀ {K : ℕ}, r + 1 ≤ K →
      (∀ k ∈ posCompositionFinset (r + 1) K, Summable (twTerm u hr k)) ∧
      (∑ k ∈ posCompositionFinset (r + 1) K, ∑' n, twTerm u hr k n) = 1 / u ^ (K - r) := by
  induction r, hr using Nat.le_induction with
  | base =>
    intro K hK
    obtain ⟨h1d_sum, h1d_eq⟩ := summable_and_sum_Icc_tsum_one_div (by omega : 1 ≤ K - 1) hu
    have hterm_eq : ∀ (k : Fin 2 → ℕ) (n : {n : Fin 1 → ℕ // Antitone n}),
        twTerm u le_rfl k n = 1 / (((n.1 0 : ℝ) + u) ^ k 0 * ((n.1 0 : ℝ) + u + 1) ^ k 1) := by
      intro k n; dsimp only [twTerm]
      rw [Fin.eq_zero ⟨0, _⟩, Fin.prod_univ_one, Fin.succ_zero_eq_one, one_div_mul_one_div]
      congr 1; ring
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rcases mem_posCompositionFinset_iff.mp hk with ⟨hk1, hksum⟩
      rw [Fin.sum_univ_two] at hksum
      have ha : k 0 ∈ Finset.Icc 1 (K - 1) := by
        have := hk1 0; have := hk1 1; rw [Finset.mem_Icc]; omega
      rw [← MultipleZeta.antitoneFinOneEquiv.symm.summable_iff]
      exact (h1d_sum (k 0) ha).congr fun j ↦ by
        simp only [Function.comp_def, hterm_eq, MultipleZeta.antitoneFinOneEquiv_symm_apply,
          show k 1 = (K - 1) + 1 - k 0 by omega]
    · rw [sum_posCompositionFinset_succ_succ (m := 0) (by omega : 1 ≤ K)]
      have huniq : posCompositionFinset 1 (K - 1) = {fun _ ↦ K - 1} := by
        ext k'; simp only [mem_posCompositionFinset_iff, Fin.forall_fin_one, Fin.sum_univ_one,
          Finset.mem_singleton]
        exact ⟨fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h.2],
          fun h ↦ by rw [h]; dsimp only; exact ⟨by omega, rfl⟩⟩
      rw [huniq, Finset.sum_singleton, ← h1d_eq]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← MultipleZeta.antitoneFinOneEquiv.symm.tsum_eq]
      refine tsum_congr fun j ↦ ?_
      rw [hterm_eq]; simp only [MultipleZeta.antitoneFinOneEquiv_symm_apply, Fin.cons_zero,
        show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cons_succ]
  | succ r hr ih =>
    intro K hK
    obtain ⟨ih_sum, ih_eq⟩ := ih (by omega : r + 1 ≤ K - 1)
    let e := antitoneHeadDiffEquiv hr
    let ψ : (Fin (r + 1) → ℕ) → ℕ → (Fin (r + 2) → ℕ) := fun k' a ↦
      Fin.cons (α := fun _ ↦ ℕ) a
        (Fin.cons (α := fun _ ↦ ℕ) (k' 0 + 1 - a) (fun i ↦ k' i.succ))
    have hfiber : ∀ k' ∈ posCompositionFinset (r + 1) (K - 1),
        (∀ a ∈ Finset.Icc 1 (k' 0), Summable (twTerm u (Nat.le_add_left 1 r) (ψ k' a))) ∧
        (∑ a ∈ Finset.Icc 1 (k' 0), ∑' n, twTerm u (Nat.le_add_left 1 r) (ψ k' a) n) =
          ∑' m, twTerm u hr k' m := by
      intro k' hk'
      have hk'0 : 1 ≤ k' 0 := (mem_posCompositionFinset_iff.mp hk').1 0
      let P : {m : Fin r → ℕ // Antitone m} → ℝ :=
        fun m ↦ ∏ i : Fin r, (1 / (((m.1 i + 1 : ℝ) + u) ^ k' i.succ))
      let g : ℕ → {m : Fin r → ℕ // Antitone m} × ℕ → ℝ := fun a p ↦
        P p.1 * (1 / (((p.2 : ℝ) + ((p.1.1 ⟨0, hr⟩ : ℝ) + u)) ^ a *
          ((p.2 : ℝ) + ((p.1.1 ⟨0, hr⟩ : ℝ) + u) + 1) ^ (k' 0 + 1 - a)))
      have hg_nn : ∀ a p, 0 ≤ g a p := fun _ ⟨_, _⟩ ↦
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
      have hg_eq : ∀ a p, twTerm u (Nat.le_add_left 1 r) (ψ k' a) (e.symm p) = g a p := by
        rintro a ⟨m, j⟩
        have h0 : (⟨0, Nat.le_add_left 1 r⟩ : Fin (r + 1)) = 0 := rfl
        simp only [twTerm, h0, Fin.prod_univ_succ, e, antitoneHeadDiffEquiv_symm_zero,
          antitoneHeadDiffEquiv_symm_succ, ψ, Fin.cons_zero, Fin.cons_succ, P, g, Nat.cast_add]
        ring
      have hm_1d : ∀ m : {m : Fin r → ℕ // Antitone m},
          (∀ a ∈ Finset.Icc 1 (k' 0), Summable (fun j : ℕ ↦ g a (m, j))) ∧
          (∑ a ∈ Finset.Icc 1 (k' 0), ∑' j : ℕ, g a (m, j)) = twTerm u hr k' m := fun m ↦ by
        obtain ⟨hs, heq⟩ := summable_and_sum_Icc_tsum_one_div hk'0
          (by positivity : 0 < (m.1 ⟨0, hr⟩ : ℝ) + u)
        refine ⟨fun a ha ↦ (hs a ha).mul_left (P m), ?_⟩
        have hmul : ∀ a ∈ Finset.Icc 1 (k' 0), (∑' j : ℕ, g a (m, j)) =
            P m * ∑' j : ℕ, 1 / (((j : ℝ) + ((m.1 ⟨0, hr⟩ : ℝ) + u)) ^ a *
              ((j : ℝ) + ((m.1 ⟨0, hr⟩ : ℝ) + u) + 1) ^ (k' 0 + 1 - a)) :=
          fun _ _ ↦ by dsimp only [g]; exact tsum_mul_left
        rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, heq]
        dsimp only [twTerm, P]; rw [mul_comm]; congr 2; ring
      have hg_sum : ∀ a ∈ Finset.Icc 1 (k' 0), Summable (g a) := fun a ha ↦
        (summable_prod_of_nonneg (hg_nn a)).mpr ⟨fun m ↦ (hm_1d m).1 a ha,
          (ih_sum k' hk').of_nonneg_of_le (fun m ↦ tsum_nonneg fun j ↦ hg_nn a (m, j)) fun m ↦
            (Finset.single_le_sum (f := fun b ↦ ∑' j : ℕ, g b (m, j))
              (fun b _ ↦ tsum_nonneg fun j ↦ hg_nn b (m, j)) ha).trans_eq (hm_1d m).2⟩
      refine ⟨fun a ha ↦
        e.symm.summable_iff.mp ((hg_sum a ha).congr fun p ↦ (hg_eq a p).symm), ?_⟩
      have hpt : ∀ a ∈ Finset.Icc 1 (k' 0),
          (∑' n, twTerm u (Nat.le_add_left 1 r) (ψ k' a) n) = ∑' m, ∑' j, g a (m, j) :=
        fun a ha ↦ by
          rw [← e.symm.tsum_eq, tsum_congr (hg_eq a)]
          exact (hg_sum a ha).tsum_prod' fun m ↦ (hm_1d m).1 a ha
      have hms : ∀ a ∈ Finset.Icc 1 (k' 0), Summable (fun m ↦ ∑' j, g a (m, j)) :=
        fun a ha ↦ ((summable_prod_of_nonneg (hg_nn a)).mp (hg_sum a ha)).2
      rw [Finset.sum_congr rfl hpt, ← Summable.tsum_finsetSum hms]
      exact tsum_congr fun m ↦ (hm_1d m).2
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · obtain ⟨k', hk', a, ha, rfl⟩ := exists_mem_posCompositionFinset_pred hk
      exact (hfiber k' hk').1 a ha
    · rw [sum_posCompositionFinset_succ_succ (by omega : 1 ≤ K),
        Finset.sum_congr rfl fun k' hk' ↦ (hfiber k' hk').2, ih_eq,
        show K - 1 - r = K - (r + 1) by omega]

/-- Summability of each individual twisted Hurwitz-star multiple series in Theorem `\label{m}`(i)
for $u > 0$, $r \ge 1$, and positive integer exponents $k_0, \dots, k_r \ge 1$. -/
theorem summable_twistedHurwitzStar {u : ℝ} (hu : 0 < u) {r : ℕ} (hr : 1 ≤ r)
    {k : Fin (r + 1) → ℕ} (hk : ∀ i, 1 ≤ k i) :
    Summable (fun n : {n : Fin r → ℕ // Antitone n} ↦
      (1 / (((n.1 ⟨0, hr⟩ + 1 : ℝ) + u - 1) ^ k 0)) *
        ∏ i : Fin r, (1 / (((n.1 i + 1 : ℝ) + u) ^ k i.succ))) := by
  have hK : r + 1 ≤ ∑ i : Fin (r + 1), k i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (r + 1)) _ ↦ hk i
  exact (summable_and_sum_posCompositionFinset_aux hu hr hK).1 k
    (mem_posCompositionFinset_iff.mpr ⟨hk, rfl⟩)

/-- **Theorem `\label{m}`(i)**: for $u > 0$, $r \ge 1$, and $K \ge r + 1$,
$$\sum_{\substack{k_0 + k_1 + \cdots + k_r = K \\ k_0, k_1, \dots, k_r \ge 1}}
  \sum_{n_1 \ge \cdots \ge n_r \ge 1}
  \frac{1}{(n_1 + u - 1)^{k_0} (n_1 + u)^{k_1} (n_2 + u)^{k_2} \cdots (n_r + u)^{k_r}}
  = \frac{1}{u^{K - r}}.$$ -/
theorem sum_posCompositionFinset_twistedHurwitzStar {u : ℝ} (hu : 0 < u) {r K : ℕ}
    (hr : 1 ≤ r) (hK : r + 1 ≤ K) :
    (∑ k ∈ posCompositionFinset (r + 1) K,
      ∑' n : {n : Fin r → ℕ // Antitone n},
        (1 / (((n.1 ⟨0, hr⟩ + 1 : ℝ) + u - 1) ^ k 0)) *
          ∏ i : Fin r, (1 / (((n.1 i + 1 : ℝ) + u) ^ k i.succ))) =
      1 / u ^ (K - r) :=
  (summable_and_sum_posCompositionFinset_aux hu hr hK).2

end CompositionsAndTheoremMI

/-! ### Admissible Index Finsets and Theorem `\label{m}`(ii) -/

section TheoremMII

/-- Decidability of `IsAdmissibleIndex` on finite natural-number lists. -/
instance instDecidablePredIsAdmissibleIndex : DecidablePred IsAdmissibleIndex
  | [] => isFalse fun h ↦ h.ne_nil rfl
  | c :: cs => decidable_of_iff (2 ≤ c ∧ ∀ x ∈ cs, 1 ≤ x) (isAdmissibleIndex_cons_iff c cs).symm

/-- The finite set of admissible $r$-tuples $(k_1, \dots, k_r)$ ($k_1 \ge 2$, $k_2, \dots, k_r \ge
1$) of total weight $K$. -/
def posAdmissibleFinset (r K : ℕ) : Finset (Fin r → ℕ) :=
  (posCompositionFinset r K).filter fun k ↦ IsAdmissibleIndex (List.ofFn k)

/-- Explicit definition of `posAdmissibleFinset`. -/
theorem posAdmissibleFinset_def (r K : ℕ) :
    posAdmissibleFinset r K =
      (posCompositionFinset r K).filter fun k ↦ IsAdmissibleIndex (List.ofFn k) := by
  unfold posAdmissibleFinset; rfl

/-- Membership characterization for `posAdmissibleFinset`. -/
@[simp, grind =]
theorem mem_posAdmissibleFinset_iff {r K : ℕ} {k : Fin r → ℕ} :
    k ∈ posAdmissibleFinset r K ↔
      (∀ i, 1 ≤ k i) ∧ ∑ i, k i = K ∧ IsAdmissibleIndex (List.ofFn k) := by
  simp only [posAdmissibleFinset, mem_filter, mem_posCompositionFinset_iff, and_assoc]

/-- Coordinatewise characterization of `posAdmissibleFinset` when $r \ge 1$. -/
theorem mem_posAdmissibleFinset_iff_of_one_le {r K : ℕ} (hr : 1 ≤ r) {k : Fin r → ℕ} :
    k ∈ posAdmissibleFinset r K ↔ 2 ≤ k ⟨0, hr⟩ ∧ (∀ i, 1 ≤ k i) ∧ ∑ i, k i = K := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  rw [mem_posAdmissibleFinset_iff, List.ofFn_succ, isAdmissibleIndex_cons_iff]
  refine ⟨fun ⟨hk1, hs, hk0, _⟩ ↦ ⟨hk0, hk1, hs⟩,
    fun ⟨hk0, hk1, hs⟩ ↦ ⟨hk1, hs, hk0, fun x hx ↦ ?_⟩⟩
  rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact hk1 i.succ

/-- For $r \ge 1$ and $K \ge r + 1$, `posAdmissibleFinset r K` is nonempty. -/
theorem posAdmissibleFinset_nonempty {r K : ℕ} (hr : 1 ≤ r) (hK : r + 1 ≤ K) :
    (posAdmissibleFinset r K).Nonempty := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  refine ⟨Fin.cons (α := fun _ ↦ ℕ) (K - r') (fun _ ↦ 1),
    (mem_posAdmissibleFinset_iff_of_one_le (Nat.le_add_left 1 r')).mpr ⟨?_, ?_, ?_⟩⟩
  · change 2 ≤ (Fin.cons (α := fun _ ↦ ℕ) (K - r') (fun _ ↦ 1)) 0
    simp only [Fin.cons_zero]; omega
  · exact fun i ↦ Fin.cases (by simp only [Fin.cons_zero]; omega) (fun _ ↦ le_rfl) i
  · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; omega

/-- The finite set of admissible index lists of depth $r$ and total weight $K$. -/
def admissibleIndexFinset (r K : ℕ) : Finset (List ℕ) :=
  (posAdmissibleFinset r K).map ⟨List.ofFn, List.ofFn_injective⟩

/-- Explicit definition of `admissibleIndexFinset`. -/
theorem admissibleIndexFinset_def (r K : ℕ) :
    admissibleIndexFinset r K =
      (posAdmissibleFinset r K).map ⟨List.ofFn, List.ofFn_injective⟩ := by
  unfold admissibleIndexFinset; rfl

/-- Membership characterization for `admissibleIndexFinset`. -/
@[simp, grind =]
theorem mem_admissibleIndexFinset_iff {r K : ℕ} {s : List ℕ} :
    s ∈ admissibleIndexFinset r K ↔ s.length = r ∧ IsAdmissibleIndex s ∧ s.sum = K := by
  simp only [admissibleIndexFinset, Finset.mem_map, Function.Embedding.coeFn_mk,
    mem_posAdmissibleFinset_iff]
  constructor
  · rintro ⟨k, ⟨_, hsum, hadm⟩, rfl⟩
    exact ⟨List.length_ofFn, hadm, by rw [List.sum_ofFn, hsum]⟩
  · rintro ⟨hlen, hadm, hsum⟩
    let k : Fin r → ℕ := fun i ↦ s[i.1]'(by omega)
    have hofFn : List.ofFn k = s := List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [k]
    exact ⟨k, ⟨fun i ↦ hadm.one_le_mem (List.getElem_mem _), by rw [← List.sum_ofFn, hofFn, hsum],
      hofFn ▸ hadm⟩, hofFn⟩

/-- For $r \ge 1$ and $K \ge r + 1$, `admissibleIndexFinset r K` is nonempty. -/
theorem admissibleIndexFinset_nonempty {r K : ℕ} (hr : 1 ≤ r) (hK : r + 1 ≤ K) :
    (admissibleIndexFinset r K).Nonempty :=
  (posAdmissibleFinset_nonempty hr hK).map

private lemma unsignedZetaStarFrom_eq_of_length {m d : ℕ} (hm : 1 ≤ m) {s : List ℕ}
    (hadm : IsAdmissibleIndex s) (hlen : s.length = d) :
    MultipleZeta.unsignedZetaStarFrom m s =
      (∑' n : {n : Fin d → ℕ // Antitone n},
        ∏ i : Fin d, 1 / (((n.1 i + m : ℕ) : ℝ) ^ (s[i.1]'(by omega)))) ∧
    Summable (fun n : {n : Fin d → ℕ // Antitone n} ↦
      ∏ i : Fin d, 1 / (((n.1 i + m : ℕ) : ℝ) ^ (s[i.1]'(by omega)))) := by
  subst hlen
  exact ⟨MultipleZeta.unsignedZetaStarFrom_def m s, MultipleZeta.summable_unsignedZetaStarFrom hm
    (fun _ hx ↦ hadm.one_le_mem hx) (fun hne ↦ hadm.two_le_head hne)⟩

/-- **Theorem `\label{m}`(ii)** (tuple form): for $m \ge 2$, $r \ge 1$, and $K \ge r + 1$,
$$\sum_{\substack{k_1 + \cdots + k_r = K \\ k_1 \ge 2,\, k_2, \dots, k_r \ge 1}}
  (k_1 - 1) \sum_{n_1 \ge n_2 \ge \cdots \ge n_r \ge m} \frac{1}{n_1^{k_1} n_2^{k_2} \cdots
  n_r^{k_r}} < \frac{1}{(m - 1)^{K - r}}.$$ -/
theorem sum_posAdmissibleFinset_unsignedZetaStarFrom_lt {m r K : ℕ}
    (hm : 2 ≤ m) (hr : 1 ≤ r) (hK : r + 1 ≤ K) :
    (∑ c ∈ posAdmissibleFinset r K,
      ((c ⟨0, hr⟩ : ℝ) - 1) * MultipleZeta.unsignedZetaStarFrom m (List.ofFn c)) <
      1 / ((m : ℝ) - 1) ^ (K - r) := by
  have hu : 0 < (m : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (m : ℝ) from Nat.ofNat_le_cast.mpr hm]
  rw [← sum_posCompositionFinset_twistedHurwitzStar hu hr hK]
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  change _ < ∑ k ∈ posCompositionFinset (r' + 2) K, ∑' n, twTerm ((m : ℝ) - 1) hr k n
  rw [sum_posCompositionFinset_succ_succ (by omega : 1 ≤ K)]
  let liftC : (Fin (r' + 1) → ℕ) → (Fin (r' + 1) → ℕ) := fun k' ↦
    Fin.cons (α := fun _ ↦ ℕ) (k' 0 + 1) (fun i ↦ k' i.succ)
  have hlift : (∑ c ∈ posAdmissibleFinset (r' + 1) K,
        ((c ⟨0, hr⟩ : ℝ) - 1) * MultipleZeta.unsignedZetaStarFrom m (List.ofFn c)) =
      ∑ k' ∈ posCompositionFinset (r' + 1) (K - 1),
        (k' 0 : ℝ) * MultipleZeta.unsignedZetaStarFrom m (List.ofFn (liftC k')) := by
    symm; refine Finset.sum_bij (fun k' _ ↦ liftC k') ?_ ?_ ?_ ?_
    · intro k' hk'
      rcases mem_posCompositionFinset_iff.mp hk' with ⟨hk'1, hk'sum⟩
      rw [mem_posAdmissibleFinset_iff_of_one_le hr]
      have h0 : (⟨0, hr⟩ : Fin (r' + 1)) = 0 := rfl
      refine ⟨by rw [h0]; simp only [liftC, Fin.cons_zero]; have := hk'1 0; omega,
        fun i ↦ Fin.cases (by simp only [liftC, Fin.cons_zero]; omega) (fun j ↦ hk'1 j.succ) i,
        ?_⟩
      rw [Fin.sum_univ_succ]; simp only [liftC, Fin.cons_zero, Fin.cons_succ]
      rw [Fin.sum_univ_succ] at hk'sum; omega
    · intro k₁ _ k₂ _ h; refine funext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
      · have h0 := congrFun h 0; simp only [liftC, Fin.cons_zero] at h0; omega
      · simpa only [liftC, Fin.cons_succ] using congrFun h j.succ
    · intro c hc
      rcases (mem_posAdmissibleFinset_iff_of_one_le hr).mp hc with ⟨hc0, hc1, hcsum⟩
      have h0 : (⟨0, hr⟩ : Fin (r' + 1)) = 0 := rfl; rw [h0] at hc0
      refine ⟨Fin.cons (α := fun _ ↦ ℕ) (c 0 - 1) (fun i ↦ c i.succ),
        mem_posCompositionFinset_iff.mpr ⟨fun i ↦ Fin.cases
          (by simp only [Fin.cons_zero]; omega) (fun j ↦ hc1 j.succ) i, ?_⟩,
        funext fun i ↦ Fin.cases (by simp only [liftC, Fin.cons_zero]; omega) (fun _ ↦ rfl) i⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [Fin.sum_univ_succ] at hcsum; omega
    · intro k' _
      have h0 : (⟨0, hr⟩ : Fin (r' + 1)) = 0 := rfl
      rw [h0]; simp only [liftC, Fin.cons_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [hlift]
  refine Finset.sum_lt_sum_of_nonempty
    (posCompositionFinset_nonempty (Nat.le_add_left 1 r') (by omega)) fun k' hk' ↦ ?_
  have hk'1 := (mem_posCompositionFinset_iff.mp hk').1
  have hk'0 : 1 ≤ k' 0 := hk'1 0
  have hcard : (k' 0 : ℝ) * MultipleZeta.unsignedZetaStarFrom m (List.ofFn (liftC k')) =
      ∑ _a ∈ Finset.Icc 1 (k' 0), MultipleZeta.unsignedZetaStarFrom m (List.ofFn (liftC k')) := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show k' 0 + 1 - 1 = k' 0 by omega]
  rw [hcard]
  refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk'0⟩⟩ fun a ha ↦ ?_
  rw [Finset.mem_Icc] at ha
  have hadm_c : IsAdmissibleIndex (List.ofFn (liftC k')) := by
    rw [List.ofFn_succ, isAdmissibleIndex_cons_iff]
    refine ⟨by simp only [liftC, Fin.cons_zero]; omega, fun x hx ↦ ?_⟩
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact hk'1 i.succ
  obtain ⟨hzeta_eq, hzeta_sum⟩ :=
    unsignedZetaStarFrom_eq_of_length (by omega : 1 ≤ m) hadm_c List.length_ofFn
  simp only [List.getElem_ofFn] at hzeta_eq hzeta_sum; rw [hzeta_eq]
  let ψk : Fin (r' + 2) → ℕ := Fin.cons (α := fun _ ↦ ℕ) a
    (Fin.cons (α := fun _ ↦ ℕ) (k' 0 + 1 - a) (fun i ↦ k' i.succ))
  have hψ_pos : ∀ i : Fin (r' + 2), 1 ≤ ψk i := fun i ↦
    Fin.cases ha.1 (fun j ↦ Fin.cases (by simp only [ψk, Fin.cons_succ, Fin.cons_zero]; omega)
      (fun i' ↦ hk'1 i'.succ) j) i
  have hterm_lt : ∀ n : {n : Fin (r' + 1) → ℕ // Antitone n},
      (∏ i : Fin (r' + 1), 1 / (((n.1 i + m : ℕ) : ℝ) ^ liftC k' i)) <
        twTerm ((m : ℝ) - 1) hr ψk n := by
    intro n; dsimp only [twTerm]
    have hn0 : (⟨0, hr⟩ : Fin (r' + 1)) = 0 := rfl
    have hsh : ∀ j : Fin (r' + 1), (n.1 j + 1 : ℝ) + ((m : ℝ) - 1) = ((n.1 j + m : ℕ) : ℝ) :=
      fun _ ↦ by push_cast; ring
    rw [hn0, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [liftC, ψk, Fin.cons_zero, Fin.cons_succ]; simp_rw [hsh]; rw [← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ (Finset.prod_pos fun _ _ ↦ by positivity)
    rw [one_div_mul_one_div]
    have hX : (2 : ℝ) ≤ ((n.1 0 + m : ℕ) : ℝ) := mod_cast le_trans hm (Nat.le_add_left m (n.1 0))
    have hpow : (((n.1 0 + m : ℕ) : ℝ) - 1) ^ a * ((n.1 0 + m : ℕ) : ℝ) ^ (k' 0 + 1 - a) <
        ((n.1 0 + m : ℕ) : ℝ) ^ (k' 0 + 1) := by
      calc (((n.1 0 + m : ℕ) : ℝ) - 1) ^ a * ((n.1 0 + m : ℕ) : ℝ) ^ (k' 0 + 1 - a)
          < ((n.1 0 + m : ℕ) : ℝ) ^ a * ((n.1 0 + m : ℕ) : ℝ) ^ (k' 0 + 1 - a) :=
            mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith) (by linarith) (by omega))
              (by positivity)
        _ = ((n.1 0 + m : ℕ) : ℝ) ^ (k' 0 + 1) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega : a ≤ k' 0 + 1)]
    exact one_div_lt_one_div_of_lt (mul_pos (pow_pos (by linarith) _) (by positivity)) hpow
  exact Summable.tsum_lt_tsum (fun n ↦ (hterm_lt n).le)
    (hterm_lt ⟨fun _ ↦ 0, antitone_const⟩) hzeta_sum (summable_twistedHurwitzStar hu hr hψ_pos)

/-- **Theorem `\label{m}`(ii)** (admissible index list form): for $m \ge 2$, $r \ge 1$, and
$K \ge r + 1$,
$$\sum_{s \in \mathrm{admissibleIndexFinset}\,r\,K}
  (s_1 - 1) \, \zeta^\star_{\ge m}(s) < \frac{1}{(m - 1)^{K - r}}.$$ -/
theorem sum_admissibleIndexFinset_unsignedZetaStarFrom_lt {m r K : ℕ}
    (hm : 2 ≤ m) (hr : 1 ≤ r) (hK : r + 1 ≤ K) :
    (∑ s ∈ (admissibleIndexFinset r K).attach,
      ((s.1.head (mem_admissibleIndexFinset_iff.mp s.2).2.1.ne_nil : ℝ) - 1) *
        MultipleZeta.unsignedZetaStarFrom m s.1) <
      1 / ((m : ℝ) - 1) ^ (K - r) := by
  have heq : (∑ s ∈ (admissibleIndexFinset r K).attach,
        ((s.1.head (mem_admissibleIndexFinset_iff.mp s.2).2.1.ne_nil : ℝ) - 1) *
          MultipleZeta.unsignedZetaStarFrom m s.1) =
      ∑ c ∈ posAdmissibleFinset r K,
        ((c ⟨0, hr⟩ : ℝ) - 1) * MultipleZeta.unsignedZetaStarFrom m (List.ofFn c) := by
    symm
    refine Finset.sum_bij (fun c hc ↦ ⟨List.ofFn c, Finset.mem_map_of_mem _ hc⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ List.ofFn_injective (Subtype.mk.inj h)) ?_ ?_
    · rintro ⟨s, hs⟩ _
      rcases Finset.mem_map.mp hs with ⟨c, hc, rfl⟩
      exact ⟨c, hc, rfl⟩
    · intro c hc
      have hhead : (List.ofFn c).head
          (mem_admissibleIndexFinset_iff.mp (Finset.mem_map_of_mem _ hc)).2.1.ne_nil =
          c ⟨0, hr⟩ := by
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
        simp [List.ofFn_succ]
      rw [hhead]
  rw [heq]
  exact sum_posAdmissibleFinset_unsignedZetaStarFrom_lt hm hr hK

end TheoremMII

end Papers.arxiv_2503_23286
