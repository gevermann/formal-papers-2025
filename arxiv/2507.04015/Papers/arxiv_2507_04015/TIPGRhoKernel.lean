module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anti-Diagonal Concavity for Separately Operator-Monotone Functions

This module proves the core analytic step in the dual proof of Mochon's theorem on time-independent
point games (TIPGs): if `F : ℝ → ℝ → ℝ` is continuous on `(0, ∞) × (0, ∞)` and lies in the dual of
the 1D EBM (expressible-by-matrices) cone on every finite rational grid in both coordinates, then
`t ↦ F t (1 - t)` is concave on `(0, 1)`.

The proof is real-variable and derivative-free, using compact-range Möbius regularization,
partial-fraction multiplicative smoothing against `ρ_N(t) = t^N / ∏_{k=1}^{2N+4} (t + a_k)`, and
an exact rational chord identity.
-/

namespace Papers.arxiv_2507_04015

open scoped BigOperators
open MeasureTheory Set Filter Topology

public section

/-- A finitely supported real function `f` on a finite grid `G ⊂ [0, ∞)` is a 1D EBM
(expressible-by-matrices) function if it has zero sum and nonpositive Stieltjes transform
`∑_{x ∈ G} f(x) / (x + λ) ≤ 0` for all `λ > 0`. -/
@[expose] def IsEBM (G : Finset ℝ) (f : ℝ → ℝ) : Prop :=
  (∑ x ∈ G, f x = 0) ∧ ∀ lam : ℝ, 0 < lam → ∑ x ∈ G, f x / (x + lam) ≤ 0

/-- Normalized operator-monotone generator `φ_t(x) = x / (t x + (1 - t))` for `t ∈ [0, 1]`,
interpolating continuously between `φ_0(x) = x`, `φ_{1/(1+λ)}(x) = (1 + λ) x / (x + λ)`, and
`φ_1(x) = 1_{x > 0}` with `φ_t(0) = 0` and `φ_t(1) = 1`. -/
@[expose] noncomputable def phiKernel (t x : ℝ) : ℝ :=
  x / (t * x + (1 - t))

/-- Rational EBM dual condition on `(0, ∞)`: `g` has nonnegative pairing with every 1D EBM
function supported on a finite set of positive rationals. -/
@[expose] def IsRatOpMon (g : ℝ → ℝ) : Prop :=
  ∀ (G : Finset ℚ), (∀ q ∈ G, (0 : ℚ) < q) →
    ∀ f : ℝ → ℝ, IsEBM (G.image (fun q : ℚ => (q : ℝ))) f →
      0 ≤ ∑ x ∈ G.image (fun q : ℚ => (q : ℝ)), f x * g x

end

/-! ### Small Helpers and Partial-Fraction Kernel `ρ_N` -/

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hps : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hps hga

private lemma continuousOn_finset_prod_real {ι : Type*} {X : Type*}
    [TopologicalSpace X] (s : Finset ι) {f : ι → X → ℝ} {t : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; rw [Finset.prod_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

public lemma integrable_finset_sum_real {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

public lemma continuousOn_finset_sum_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} {t : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

public lemma integral_finset_sum_real {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Rational pole nodes `1 + (k + 1) / ((N + 1) (2N + 4))` for the approximate identity `ρ_N`. -/
public noncomputable def rhoPtsQ (N : ℕ) (k : Fin (2 * N + 4)) : ℚ :=
  1 + ((k.1 + 1 : ℚ)) / (((N + 1 : ℚ)) * ((2 * N + 4 : ℚ)))

/-- Real-valued pole nodes `rhoPts N k` coerced from `rhoPtsQ N k`. -/
public noncomputable def rhoPts (N : ℕ) (k : Fin (2 * N + 4)) : ℝ :=
  (rhoPtsQ N k : ℝ)

private lemma rhoPtsQ_pos (N : ℕ) (k : Fin (2 * N + 4)) : (0 : ℚ) < rhoPtsQ N k := by
  unfold rhoPtsQ
  have h1 : (0 : ℚ) < (k.1 : ℚ) + 1 := by positivity
  have h2 : (0 : ℚ) < ((N : ℚ) + 1) * (2 * (N : ℚ) + 4) := by positivity
  linarith [div_pos h1 h2]

private lemma rhoPts_gt_one (N : ℕ) (k : Fin (2 * N + 4)) : 1 < rhoPts N k := by
  simp only [rhoPts, rhoPtsQ]
  push_cast
  have h1 : (0 : ℝ) < (k.1 : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < ((N : ℝ) + 1) * (2 * (N : ℝ) + 4) := by positivity
  linarith [div_pos h1 h2]

public lemma rhoPts_pos (N : ℕ) (k : Fin (2 * N + 4)) : 0 < rhoPts N k :=
  lt_trans zero_lt_one (rhoPts_gt_one N k)

private lemma rhoPts_le (N : ℕ) (k : Fin (2 * N + 4)) :
    rhoPts N k ≤ 1 + 1 / ((N : ℝ) + 1) := by
  simp only [rhoPts, rhoPtsQ]
  push_cast
  have hk : ((k.1 : ℝ) + 1) ≤ 2 * (N : ℝ) + 4 := by
    have := k.2
    exact_mod_cast this
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hM : (0 : ℝ) < 2 * (N : ℝ) + 4 := by positivity
  have hdiv : ((k.1 : ℝ) + 1) / (((N : ℝ) + 1) * (2 * (N : ℝ) + 4)) ≤ 1 / ((N : ℝ) + 1) := by
    rw [div_le_div_iff₀ (mul_pos hN hM) hN]
    nlinarith
  linarith

private lemma rhoPts_strictMono (N : ℕ) : StrictMono (rhoPts N) := by
  intro i j hij
  simp only [rhoPts, rhoPtsQ]
  push_cast
  have hden : (0 : ℝ) < ((N : ℝ) + 1) * (2 * (N : ℝ) + 4) := by positivity
  have hnum : (i.1 : ℝ) + 1 < (j.1 : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hij 1
  linarith [div_lt_div_of_pos_right hnum hden]

private lemma rhoPts_injective (N : ℕ) : Function.Injective (rhoPts N) :=
  (rhoPts_strictMono N).injective

/-- Partial-fraction residue coefficient of `rhoKernel N` at the pole `-rhoPts N k`. -/
public noncomputable def rhoCoeff (N : ℕ) (k : Fin (2 * N + 4)) : ℝ :=
  (-rhoPts N k) ^ N / ∏ j ∈ Finset.univ.erase k, (rhoPts N j - rhoPts N k)

/-- Rational approximate-identity kernel `ρ_N(t) = t^N / ∏_k (t + a_k)` on `(0, ∞)`. -/
public noncomputable def rhoKernel (N : ℕ) (t : ℝ) : ℝ :=
  t ^ N / ∏ k : Fin (2 * N + 4), (t + rhoPts N k)

public lemma rhoKernel_nonneg {N : ℕ} {t : ℝ} (ht : 0 ≤ t) : 0 ≤ rhoKernel N t := by
  unfold rhoKernel
  exact div_nonneg (pow_nonneg ht N)
    (Finset.prod_nonneg (fun k _ => by linarith [rhoPts_pos N k]))

private lemma prod_sub_ne_zero (N : ℕ) (k : Fin (2 * N + 4)) :
    ∏ j ∈ Finset.univ.erase k, (rhoPts N j - rhoPts N k) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [Finset.mem_erase] at hj
  exact sub_ne_zero.mpr (fun h => hj.1 (rhoPts_injective N h))

private lemma poly_partial_fraction_identity (N : ℕ) :
    (Polynomial.X : Polynomial ℝ) ^ N =
      ∑ k : Fin (2 * N + 4),
        Polynomial.C (rhoCoeff N k) *
          ∏ j ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (rhoPts N j)) := by
  classical
  let P : Polynomial ℝ := Polynomial.X ^ N
  let Q : Polynomial ℝ :=
    ∑ k : Fin (2 * N + 4),
      Polynomial.C (rhoCoeff N k) *
        ∏ j ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (rhoPts N j))
  suffices h : P - Q = 0 from sub_eq_zero.mp h
  by_contra hne
  have hdegP : P.natDegree ≤ 2 * N + 3 := by
    simp only [P, Polynomial.natDegree_X_pow]
    omega
  have hdeg_term : ∀ k : Fin (2 * N + 4),
      (Polynomial.C (rhoCoeff N k) *
        ∏ j ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (rhoPts N j))).natDegree ≤
      2 * N + 3 := by
    intro k
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc ∑ j ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (rhoPts N j)).natDegree
        ≤ ∑ _j ∈ Finset.univ.erase k, 1 := by
          apply Finset.sum_le_sum
          intro j _
          rw [Polynomial.natDegree_X_add_C]
      _ = (Finset.univ.erase k).card := by simp
      _ = 2 * N + 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
          omega
  have hdegQ : Q.natDegree ≤ 2 * N + 3 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k _ => hdeg_term k)
  have hdegPQ : (P - Q).natDegree ≤ 2 * N + 3 :=
    le_trans (Polynomial.natDegree_sub_le P Q) (max_le hdegP hdegQ)
  have heval : ∀ k : Fin (2 * N + 4), (P - Q).eval (-rhoPts N k) = 0 := by
    intro k
    rw [Polynomial.eval_sub, sub_eq_zero]
    have hP : P.eval (-rhoPts N k) = (-rhoPts N k) ^ N := by
      simp [P]
    have hQ : Q.eval (-rhoPts N k) =
        ∑ i : Fin (2 * N + 4),
          rhoCoeff N i * ∏ j ∈ Finset.univ.erase i, (-rhoPts N k + rhoPts N j) := by
      change (Polynomial.evalRingHom (-rhoPts N k)) Q = _
      dsimp only [Q]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, map_prod]
      simp [Polynomial.evalRingHom]
    rw [hP, hQ, Finset.sum_eq_single k]
    · unfold rhoCoeff
      have hne0 := prod_sub_ne_zero N k
      have hprod : ∏ j ∈ Finset.univ.erase k, (-rhoPts N k + rhoPts N j) =
          ∏ j ∈ Finset.univ.erase k, (rhoPts N j - rhoPts N k) :=
        Finset.prod_congr rfl (fun j _ => by ring)
      rw [hprod, div_mul_cancel₀ _ hne0]
    · intro i _ hik
      have hmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
      rw [Finset.prod_eq_zero hmem (by ring), mul_zero]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  let S : Finset ℝ := Finset.univ.image (fun k : Fin (2 * N + 4) => -rhoPts N k)
  have hScard : S.card = 2 * N + 4 := by
    rw [Finset.card_image_of_injective _ (fun i j h => rhoPts_injective N (neg_inj.mp h)),
      Finset.card_fin]
  have hSsub : S.val ⊆ (P - Q).roots := by
    intro r hr
    rw [Finset.mem_val, Finset.mem_image] at hr
    rcases hr with ⟨k, _, rfl⟩
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact heval k
  have hle : S.card ≤ (P - Q).roots.card := by
    have := Multiset.card_le_card (Multiset.le_iff_subset (Finset.nodup S) |>.mpr hSsub)
    simpa using this
  have hroots := Polynomial.card_roots' (P - Q)
  omega

private lemma rhoKernel_eq_sum_div {N : ℕ} {t : ℝ} (ht : ∀ k, t + rhoPts N k ≠ 0) :
    rhoKernel N t = ∑ k : Fin (2 * N + 4), rhoCoeff N k / (t + rhoPts N k) := by
  have hid := congr_arg (Polynomial.evalRingHom t) (poly_partial_fraction_identity N)
  rw [map_pow, map_sum] at hid
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, map_mul, map_prod,
    Polynomial.eval_C, Polynomial.eval_add] at hid
  unfold rhoKernel
  rw [hid, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  have hsplit : ∏ j : Fin (2 * N + 4), (t + rhoPts N j) =
      (t + rhoPts N k) * ∏ j ∈ Finset.univ.erase k, (t + rhoPts N j) :=
    (Finset.mul_prod_erase Finset.univ (fun j => t + rhoPts N j) (Finset.mem_univ k)).symm
  have herase_ne : ∏ j ∈ Finset.univ.erase k, (t + rhoPts N j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => ht j)
  rw [hsplit, mul_div_mul_right _ _ herase_ne]

private lemma sum_rhoCoeff_eq_zero (N : ℕ) :
    ∑ k : Fin (2 * N + 4), rhoCoeff N k = 0 := by
  have hid := congr_arg (Polynomial.lcoeff ℝ (2 * N + 3)) (poly_partial_fraction_identity N)
  rw [map_sum] at hid
  simp only [Polynomial.lcoeff_apply] at hid
  have hLHS : ((Polynomial.X : Polynomial ℝ) ^ N).coeff (2 * N + 3) = 0 := by
    rw [Polynomial.coeff_X_pow]
    split_ifs with h
    · omega
    · rfl
  rw [hLHS] at hid
  symm
  convert hid using 2 with k _
  rw [Polynomial.coeff_C_mul]
  have hmonic : (∏ j ∈ Finset.univ.erase k,
      (Polynomial.X + Polynomial.C (rhoPts N j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)
  have hdeg : (∏ j ∈ Finset.univ.erase k,
      (Polynomial.X + Polynomial.C (rhoPts N j))).natDegree = 2 * N + 3 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
  have hcoeff : (∏ j ∈ Finset.univ.erase k,
      (Polynomial.X + Polynomial.C (rhoPts N j))).coeff (2 * N + 3) = 1 := by
    rw [← hdeg]
    exact hmonic.leadingCoeff
  rw [hcoeff, mul_one]

public lemma rho_ebm_eval_nonpos (N : ℕ) {g : ℝ → ℝ} (hg : IsRatOpMon g)
    {R δ lam : ℚ} (hR : 0 < R) (hδ : 0 < δ) (hlam : 0 < lam) :
    ∑ k : Fin (2 * N + 4),
      rhoCoeff N k *
        g ((δ : ℝ) + (R : ℝ) * (rhoPts N k * (lam : ℝ)) /
          ((R : ℝ) + rhoPts N k * (lam : ℝ))) ≤ 0 := by
  classical
  let mapQ : Fin (2 * N + 4) → ℚ := fun k =>
    δ + R * (rhoPtsQ N k * lam) / (R + rhoPtsQ N k * lam)
  have hmapQ_pos : ∀ k, (0 : ℚ) < mapQ k := by
    intro k
    have ha := rhoPtsQ_pos N k
    exact add_pos hδ (div_pos (mul_pos hR (mul_pos ha hlam)) (add_pos hR (mul_pos ha hlam)))
  have hmapQ_inj : Function.Injective mapQ := by
    intro i j hij
    have h1 : R * (rhoPtsQ N i * lam) / (R + rhoPtsQ N i * lam) =
        R * (rhoPtsQ N j * lam) / (R + rhoPtsQ N j * lam) := add_left_cancel hij
    have hdi : R + rhoPtsQ N i * lam ≠ 0 := ne_of_gt (add_pos hR (mul_pos (rhoPtsQ_pos N i) hlam))
    have hdj : R + rhoPtsQ N j * lam ≠ 0 := ne_of_gt (add_pos hR (mul_pos (rhoPtsQ_pos N j) hlam))
    rw [div_eq_div_iff hdi hdj] at h1
    have h2 : R ^ 2 * lam * (rhoPtsQ N i - rhoPtsQ N j) = 0 := by linarith
    have hcoef : R ^ 2 * lam ≠ 0 := mul_ne_zero (pow_ne_zero 2 (ne_of_gt hR)) (ne_of_gt hlam)
    have heqQ : rhoPtsQ N i = rhoPtsQ N j := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hcoef)
    exact rhoPts_injective N (by simp only [rhoPts, heqQ])
  let G : Finset ℚ := Finset.univ.image mapQ
  have hGpos : ∀ q ∈ G, (0 : ℚ) < q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩
    exact hmapQ_pos k
  let mapR : Fin (2 * N + 4) → ℝ := fun k => (mapQ k : ℝ)
  have hmapR_inj : Function.Injective mapR := fun i j h => hmapQ_inj (Rat.cast_injective h)
  have hmapR_eq : ∀ k, mapR k =
      (δ : ℝ) + (R : ℝ) * (rhoPts N k * (lam : ℝ)) / ((R : ℝ) + rhoPts N k * (lam : ℝ)) := by
    intro k; simp only [mapR, mapQ, rhoPts]; push_cast; rfl
  let f : ℝ → ℝ := fun x =>
    if h : ∃ k : Fin (2 * N + 4), mapR k = x then -rhoCoeff N (Classical.choose h) else 0
  have hf_val : ∀ k : Fin (2 * N + 4), f (mapR k) = -rhoCoeff N k := by
    intro k
    have hex : ∃ j : Fin (2 * N + 4), mapR j = mapR k := ⟨k, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    rw [hmapR_inj (Classical.choose_spec hex)]
  have hGim : G.image (fun q : ℚ => (q : ℝ)) = Finset.univ.image mapR := by
    ext x
    simp only [G, Finset.mem_image, Finset.mem_univ, true_and, mapR]
    exact ⟨fun ⟨_, ⟨k, hk⟩, hq⟩ => ⟨k, by rw [← hq, ← hk]⟩,
      fun ⟨k, hk⟩ => ⟨mapQ k, ⟨k, rfl⟩, hk⟩⟩
  have hEBM : IsEBM (G.image (fun q : ℚ => (q : ℝ))) f := by
    rw [hGim]
    constructor
    · rw [Finset.sum_image (fun i _ j _ h => hmapR_inj h)]
      simp_rw [hf_val, Finset.sum_neg_distrib, sum_rhoCoeff_eq_zero, neg_zero]
    · intro mu hmu
      rw [Finset.sum_image (fun i _ j _ h => hmapR_inj h)]
      have hR' : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
      have hδ' : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
      have hlam' : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
      let mu' : ℝ := ((δ : ℝ) + mu) * (R : ℝ) / ((R : ℝ) + (δ : ℝ) + mu)
      have hmu' : 0 < mu' := by positivity
      have hterm : ∀ k : Fin (2 * N + 4),
          f (mapR k) / (mapR k + mu) =
            (-rhoCoeff N k) / ((R : ℝ) + (δ : ℝ) + mu) +
            (-rhoCoeff N k) * ((R : ℝ) ^ 2 / ((R : ℝ) + (δ : ℝ) + mu) ^ 2) /
              (rhoPts N k * (lam : ℝ) + mu') := by
        intro k
        rw [hf_val, hmapR_eq]
        have ha : 0 < rhoPts N k := rhoPts_pos N k
        have hd1 : (R : ℝ) + rhoPts N k * (lam : ℝ) ≠ 0 := by positivity
        have hd2 : (R : ℝ) + (δ : ℝ) + mu ≠ 0 := by positivity
        have hd3 : rhoPts N k * (lam : ℝ) + mu' ≠ 0 := by positivity
        have hd4 : (δ : ℝ) + (R : ℝ) * (rhoPts N k * (lam : ℝ)) /
            ((R : ℝ) + rhoPts N k * (lam : ℝ)) + mu ≠ 0 := by positivity
        dsimp only [mu'] at hd3 ⊢
        field_simp
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : ∑ k : Fin (2 * N + 4), (-rhoCoeff N k) / ((R : ℝ) + (δ : ℝ) + mu) = 0 := by
        rw [← Finset.sum_div, Finset.sum_neg_distrib, sum_rhoCoeff_eq_zero, neg_zero, zero_div]
      rw [h1, zero_add]
      have h2 : ∑ k : Fin (2 * N + 4),
            (-rhoCoeff N k) * ((R : ℝ) ^ 2 / ((R : ℝ) + (δ : ℝ) + mu) ^ 2) /
              (rhoPts N k * (lam : ℝ) + mu') =
          -((R : ℝ) ^ 2 / ((R : ℝ) + (δ : ℝ) + mu) ^ 2) * (1 / (lam : ℝ)) *
            rhoKernel N (mu' / (lam : ℝ)) := by
        rw [rhoKernel_eq_sum_div (fun k => by have := rhoPts_pos N k; positivity)]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        have ha : 0 < rhoPts N k := rhoPts_pos N k
        field_simp
        ring
      rw [h2]
      have hpos1 : 0 ≤ (R : ℝ) ^ 2 / ((R : ℝ) + (δ : ℝ) + mu) ^ 2 := by positivity
      have hpos2 : 0 ≤ 1 / (lam : ℝ) := by positivity
      have hpos3 : 0 ≤ rhoKernel N (mu' / (lam : ℝ)) := rhoKernel_nonneg (by positivity)
      nlinarith [mul_nonneg (mul_nonneg hpos1 hpos2) hpos3]
  have hge := hg G hGpos f hEBM
  rw [hGim, Finset.sum_image (fun i _ j _ h => hmapR_inj h)] at hge
  have hsum : ∑ k : Fin (2 * N + 4), f (mapR k) * g (mapR k) =
      -(∑ k : Fin (2 * N + 4), rhoCoeff N k * g (mapR k)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => by rw [hf_val]; ring)
  rw [hsum] at hge
  have : ∑ k : Fin (2 * N + 4), rhoCoeff N k * g (mapR k) ≤ 0 := by linarith
  simpa only [hmapR_eq] using this

/-! ### Exact Derivative-Free Chord Kernel Identity -/

/-- Two-dimensional product smoothing kernel `(1/t) ρ_N(u/t) · (1/(1 - t)) ρ_N(v/(1 - t))`. -/
@[expose] public noncomputable def kernel2D (N : ℕ) (u v t : ℝ) : ℝ :=
  (1 / t) * rhoKernel N (u / t) * ((1 / (1 - t)) * rhoKernel N (v / (1 - t)))

/-- Evaluation formula for `kernel2D`. -/
public lemma kernel2D_apply (N : ℕ) (u v t : ℝ) :
    kernel2D N u v t =
      (1 / t) * rhoKernel N (u / t) * ((1 / (1 - t)) * rhoKernel N (v / (1 - t))) :=
  rfl

/-- Nonnegativity of `kernel2D` on `(0, ∞) × (0, ∞)` for `t ∈ (0, 1)`. -/
public lemma kernel2D_nonneg (N : ℕ) {u v t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht0 : 0 < t) (ht1 : t < 1) : 0 ≤ kernel2D N u v t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  exact mul_nonneg (mul_nonneg (by positivity) (rhoKernel_nonneg (div_pos hu ht0).le))
    (mul_nonneg (by positivity) (rhoKernel_nonneg (div_pos hv h1t).le))

private lemma inv_mul_rhoKernel_eq_sum {N : ℕ} {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    (1 / t) * rhoKernel N (u / t) =
      ∑ k : Fin (2 * N + 4), rhoCoeff N k / (u + rhoPts N k * t) := by
  rw [rhoKernel_eq_sum_div (fun k => by have := rhoPts_pos N k; positivity)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have ha := rhoPts_pos N k
  field_simp

private lemma chord_inv_identity {u a t0 t1 th : ℝ}
    (h1 : u + a * ((1 - th) * t0 + th * t1) ≠ 0)
    (h2 : u + a * t0 ≠ 0) (h3 : u + a * t1 ≠ 0) :
    1 / (u + a * ((1 - th) * t0 + th * t1)) -
        (1 - th) / (u + a * t0) - th / (u + a * t1) =
      -(th * (1 - th) * a ^ 2 * (t1 - t0) ^ 2) /
        ((u + a * ((1 - th) * t0 + th * t1)) * (u + a * t0) * (u + a * t1)) := by
  field_simp
  ring

public lemma chord_kernel2D_identity (N : ℕ) {u v t0 t1 th : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (ht0 : 0 < t0) (ht0' : t0 < 1) (ht1 : 0 < t1) (ht1' : t1 < 1)
    (hth0 : 0 < th) (hth1 : th < 1) :
    let t := (1 - th) * t0 + th * t1
    kernel2D N u v t - (1 - th) * kernel2D N u v t0 - th * kernel2D N u v t1 =
      (∑ k : Fin (2 * N + 4),
        (-(th * (1 - th) * (rhoPts N k) ^ 2 * (t1 - t0) ^ 2) /
            ((u + rhoPts N k * t) * (u + rhoPts N k * t0) * (u + rhoPts N k * t1))) *
          rhoCoeff N k * (1 / (u / rhoPts N k + 1)) * rhoKernel N (v / (u / rhoPts N k + 1))) +
      (∑ l : Fin (2 * N + 4),
        (-(th * (1 - th) * (rhoPts N l) ^ 2 * (t1 - t0) ^ 2) /
            ((v + rhoPts N l * (1 - t)) * (v + rhoPts N l * (1 - t0)) *
              (v + rhoPts N l * (1 - t1)))) *
          rhoCoeff N l * (1 / (v / rhoPts N l + 1)) * rhoKernel N (u / (v / rhoPts N l + 1))) := by
  intro t
  have ht_pos : 0 < t := by nlinarith
  have ht_lt : t < 1 := by nlinarith
  have hK : ∀ s : ℝ, 0 < s → s < 1 →
      kernel2D N u v s =
        (∑ k : Fin (2 * N + 4),
          (rhoCoeff N k / (u + rhoPts N k * s)) *
            ((1 / (u / rhoPts N k + 1)) * rhoKernel N (v / (u / rhoPts N k + 1)))) +
        (∑ l : Fin (2 * N + 4),
          (rhoCoeff N l / (v + rhoPts N l * (1 - s))) *
            ((1 / (v / rhoPts N l + 1)) * rhoKernel N (u / (v / rhoPts N l + 1)))) := by
    intro s hs0 hs1
    unfold kernel2D
    rw [inv_mul_rhoKernel_eq_sum hu hs0, inv_mul_rhoKernel_eq_sum hv (sub_pos.mpr hs1)]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsplit : ∀ k l : Fin (2 * N + 4),
        rhoCoeff N k / (u + rhoPts N k * s) * (rhoCoeff N l / (v + rhoPts N l * (1 - s))) =
        (rhoCoeff N k / (u + rhoPts N k * s)) *
          (rhoCoeff N l / (v + rhoPts N l * (u / rhoPts N k + 1))) +
        (rhoCoeff N l / (v + rhoPts N l * (1 - s))) *
          (rhoCoeff N k / (u + rhoPts N k * (v / rhoPts N l + 1))) := by
      intro k l
      have hak := rhoPts_pos N k
      have hal := rhoPts_pos N l
      have h1s : 0 < 1 - s := sub_pos.mpr hs1
      have hd1 : u + rhoPts N k * s ≠ 0 := by positivity
      have hd2 : v + rhoPts N l * (1 - s) ≠ 0 := by positivity
      have hd3 : v + rhoPts N l * (u / rhoPts N k + 1) ≠ 0 := by positivity
      have hd4 : u + rhoPts N k * (v / rhoPts N l + 1) ≠ 0 := by positivity
      field_simp
      ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.mul_sum]
      have hak := rhoPts_pos N k
      rw [← inv_mul_rhoKernel_eq_sum hv (by positivity)]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [← Finset.mul_sum]
      have hal := rhoPts_pos N l
      rw [← inv_mul_rhoKernel_eq_sum hu (by positivity)]
  rw [hK t ht_pos ht_lt, hK t0 ht0 ht0', hK t1 ht1 ht1']
  have hlin : ∀ (A B A0 B0 A1 B1 : ℝ),
      (A + B) - (1 - th) * (A0 + B0) - th * (A1 + B1) =
      (A - (1 - th) * A0 - th * A1) + (B - (1 - th) * B0 - th * B1) := by intros; ring
  rw [hlin]
  congr 1
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hak := rhoPts_pos N k
    have hch := chord_inv_identity (u := u) (a := rhoPts N k) (t0 := t0) (t1 := t1) (th := th)
      (by positivity) (by positivity) (by positivity)
    have hfac : rhoCoeff N k / (u + rhoPts N k * t) -
        (1 - th) * (rhoCoeff N k / (u + rhoPts N k * t0)) -
        th * (rhoCoeff N k / (u + rhoPts N k * t1)) =
        rhoCoeff N k * (1 / (u + rhoPts N k * t) - (1 - th) / (u + rhoPts N k * t0) -
          th / (u + rhoPts N k * t1)) := by ring
    calc _ = (rhoCoeff N k / (u + rhoPts N k * t) -
            (1 - th) * (rhoCoeff N k / (u + rhoPts N k * t0)) -
            th * (rhoCoeff N k / (u + rhoPts N k * t1))) *
            (1 / (u / rhoPts N k + 1) * rhoKernel N (v / (u / rhoPts N k + 1))) := by ring
      _ = _ := by rw [hfac, hch]; ring
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have hal := rhoPts_pos N l
    have h1t : 1 - t = (1 - th) * (1 - t0) + th * (1 - t1) := by dsimp only [t]; ring
    have hch := chord_inv_identity (u := v) (a := rhoPts N l) (t0 := 1 - t0) (t1 := 1 - t1)
      (th := th) (by rw [← h1t]; have := sub_pos.mpr ht_lt; positivity)
      (by have := sub_pos.mpr ht0'; positivity) (by have := sub_pos.mpr ht1'; positivity)
    rw [← h1t, show ((1 - t1) - (1 - t0)) ^ 2 = (t1 - t0) ^ 2 by ring] at hch
    have hfac : rhoCoeff N l / (v + rhoPts N l * (1 - t)) -
        (1 - th) * (rhoCoeff N l / (v + rhoPts N l * (1 - t0))) -
        th * (rhoCoeff N l / (v + rhoPts N l * (1 - t1))) =
        rhoCoeff N l * (1 / (v + rhoPts N l * (1 - t)) - (1 - th) / (v + rhoPts N l * (1 - t0)) -
          th / (v + rhoPts N l * (1 - t1))) := by ring
    calc _ = (rhoCoeff N l / (v + rhoPts N l * (1 - t)) -
            (1 - th) * (rhoCoeff N l / (v + rhoPts N l * (1 - t0))) -
            th * (rhoCoeff N l / (v + rhoPts N l * (1 - t1)))) *
            (1 / (v / rhoPts N l + 1) * rhoKernel N (u / (v / rhoPts N l + 1))) := by ring
      _ = _ := by rw [hfac, hch]; ring

/-! ### Integrability and Approximate-Identity Bounds for `ρ_N` -/

public lemma integrableOn_inv_add_pow {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun x : ℝ => 1 / (x + c) ^ n) (Ioi 0) := by
  have hint : IntegrableOn (fun x : ℝ => (x + c) ^ (-(n : ℝ))) (Ioi 0) := by
    apply integrableOn_add_rpow_Ioi_of_lt
    · have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    · linarith
  refine hint.congr_fun (fun x hx => ?_) measurableSet_Ioi
  dsimp only
  have hpos : 0 < x + c := add_pos hx hc
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, one_div]

private lemma rhoKernel_le_base (N : ℕ) {t : ℝ} (ht : 0 < t) :
    rhoKernel N t ≤ (t / (t + 1) ^ 2) ^ N * (1 / (t + 1) ^ 4) := by
  unfold rhoKernel
  have hprod_ge : (t + 1) ^ (2 * N + 4) ≤ ∏ k : Fin (2 * N + 4), (t + rhoPts N k) := by
    calc (t + 1) ^ (2 * N + 4)
        = ∏ _k : Fin (2 * N + 4), (t + 1) := by simp
      _ ≤ ∏ k : Fin (2 * N + 4), (t + rhoPts N k) :=
          finset_prod_le_prod_nonneg Finset.univ (fun _ _ => by positivity)
            (fun k _ => by linarith [rhoPts_gt_one N k])
  have hden_pos : 0 < (t + 1) ^ (2 * N + 4) := by positivity
  calc t ^ N / ∏ k : Fin (2 * N + 4), (t + rhoPts N k)
      ≤ t ^ N / (t + 1) ^ (2 * N + 4) :=
        div_le_div_of_nonneg_left (pow_nonneg ht.le N) hden_pos hprod_ge
    _ = (t / (t + 1) ^ 2) ^ N * (1 / (t + 1) ^ 4) := by
        have h1 : (t + 1) ^ (2 * N + 4) = ((t + 1) ^ 2) ^ N * (t + 1) ^ 4 := by
          rw [pow_add, pow_mul]
        rw [h1, div_pow, div_mul_div_comm, mul_one]

private lemma div_add_one_sq_le_quarter {t : ℝ} (ht : 0 ≤ t) :
    t / (t + 1) ^ 2 ≤ 1 / 4 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
  nlinarith [sq_nonneg (t - 1)]

private lemma rhoKernel_le_inv_quartic (N : ℕ) {t : ℝ} (ht : 0 < t) :
    rhoKernel N t ≤ (1 / 4 : ℝ) ^ N * (1 / (t + 1) ^ 4) := by
  calc rhoKernel N t
      ≤ (t / (t + 1) ^ 2) ^ N * (1 / (t + 1) ^ 4) := rhoKernel_le_base N ht
    _ ≤ (1 / 4 : ℝ) ^ N * (1 / (t + 1) ^ 4) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (div_add_one_sq_le_quarter ht.le) N) (by positivity)

public lemma continuousOn_rhoKernel (N : ℕ) : ContinuousOn (rhoKernel N) (Ioi 0) := by
  unfold rhoKernel
  refine ContinuousOn.div (continuous_pow N).continuousOn ?_ (fun t ht => ?_)
  · exact continuousOn_finset_prod_real Finset.univ
      (fun k _ => (continuous_id.add continuous_const).continuousOn)
  · exact Finset.prod_ne_zero_iff.mpr (fun k _ => by linarith [mem_Ioi.mp ht, rhoPts_pos N k])

public lemma integrableOn_rhoKernel (N : ℕ) : IntegrableOn (rhoKernel N) (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ => (1 / 4 : ℝ) ^ N * (1 / (t + 1) ^ 4)) (Ioi 0) :=
    (integrableOn_inv_add_pow zero_lt_one (by norm_num : 2 ≤ 4)).const_mul _
  refine hdom.mono' ((continuousOn_rhoKernel N).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (rhoKernel_nonneg ht.le)]
  exact rhoKernel_le_inv_quartic N ht

public lemma integrableOn_rhoKernel_div (N : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => (1 / c) * rhoKernel N (u / c)) (Ioi 0) := by
  have hdom : IntegrableOn (fun u : ℝ => ((1 / 4 : ℝ) ^ N * c ^ 3) * (1 / (u + c) ^ 4)) (Ioi 0) :=
    (integrableOn_inv_add_pow hc (by norm_num : 2 ≤ 4)).const_mul _
  have hcont : ContinuousOn (fun u : ℝ => (1 / c) * rhoKernel N (u / c)) (Ioi 0) :=
    continuousOn_const.mul
      ((continuousOn_rhoKernel N).comp (continuousOn_id.div_const c) (fun u hu => div_pos hu hc))
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (rhoKernel_nonneg (div_pos hu' hc).le))]
  have h1 := rhoKernel_le_inv_quartic N (div_pos hu' hc)
  have h2 : (1 / c) * ((1 / 4 : ℝ) ^ N * (1 / (u / c + 1) ^ 4)) =
      ((1 / 4 : ℝ) ^ N * c ^ 3) * (1 / (u + c) ^ 4) := by
    have huc : u + c ≠ 0 := by positivity
    field_simp
  calc (1 / c) * rhoKernel N (u / c)
      ≤ (1 / c) * ((1 / 4 : ℝ) ^ N * (1 / (u / c + 1) ^ 4)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((1 / 4 : ℝ) ^ N * c ^ 3) * (1 / (u + c) ^ 4) := h2

/-- Total `L¹` mass `∫_{0}^{∞} ρ_N(t) dt` of the approximate-identity kernel `rhoKernel N`. -/
@[expose] public noncomputable def rhoMass (N : ℕ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), rhoKernel N t

private lemma rhoMass_lower_bound (N : ℕ) :
    (1 / 4 : ℝ) ^ N * (1 / (16 * Real.exp 6 * ((N : ℝ) + 1))) ≤ rhoMass N := by
  let a : ℝ := 1
  let b : ℝ := 1 + 1 / ((N : ℝ) + 1)
  have hab : a < b := by
    dsimp only [a, b]
    linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun t ht => lt_trans zero_lt_one ht.1
  have hpt : ∀ t ∈ Ioc a b,
      (1 / 4 : ℝ) ^ N * (1 / (16 * Real.exp 6)) ≤ rhoKernel N t := by
    intro t ht
    have ht1 : 1 ≤ t := ht.1.le
    have htb : t ≤ 1 + 1 / ((N : ℝ) + 1) := ht.2
    unfold rhoKernel
    have htN : 1 ≤ t ^ N := one_le_pow₀ ht1
    have hprod : ∏ k : Fin (2 * N + 4), (t + rhoPts N k) ≤
        (2 * (1 + 1 / ((N : ℝ) + 1))) ^ (2 * N + 4) := by
      calc ∏ k : Fin (2 * N + 4), (t + rhoPts N k)
          ≤ ∏ _k : Fin (2 * N + 4), (2 * (1 + 1 / ((N : ℝ) + 1))) :=
            finset_prod_le_prod_nonneg Finset.univ (fun k _ => by linarith [rhoPts_pos N k])
              (fun k _ => by linarith [rhoPts_le N k])
        _ = (2 * (1 + 1 / ((N : ℝ) + 1))) ^ (2 * N + 4) := by simp
    have hexp : (1 + 1 / ((N : ℝ) + 1)) ^ (2 * N + 4) ≤ Real.exp 6 := by
      have h1 : 1 + 1 / ((N : ℝ) + 1) ≤ Real.exp (1 / ((N : ℝ) + 1)) := by
        linarith [Real.add_one_le_exp (1 / ((N : ℝ) + 1))]
      calc (1 + 1 / ((N : ℝ) + 1)) ^ (2 * N + 4)
          ≤ (Real.exp (1 / ((N : ℝ) + 1))) ^ (2 * N + 4) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ = Real.exp (((2 * N + 4 : ℕ) : ℝ) * (1 / ((N : ℝ) + 1))) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp 6 := by
            apply Real.exp_le_exp.mpr
            have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
            rw [mul_one_div, div_le_iff₀ hN]
            push_cast
            linarith
    have hden_le : (2 * (1 + 1 / ((N : ℝ) + 1))) ^ (2 * N + 4) ≤
        (4 : ℝ) ^ N * (16 * Real.exp 6) := by
      rw [mul_pow, show (2 : ℝ) ^ (2 * N + 4) = (4 : ℝ) ^ N * 16 by rw [pow_add, pow_mul]; norm_num]
      calc (4 : ℝ) ^ N * 16 * (1 + 1 / ((N : ℝ) + 1)) ^ (2 * N + 4)
          ≤ (4 : ℝ) ^ N * 16 * Real.exp 6 := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (4 : ℝ) ^ N * (16 * Real.exp 6) := by ring
    have hprod_pos : 0 < ∏ k : Fin (2 * N + 4), (t + rhoPts N k) :=
      Finset.prod_pos (fun k _ => by linarith [rhoPts_pos N k])
    calc (1 / 4 : ℝ) ^ N * (1 / (16 * Real.exp 6))
        = 1 / ((4 : ℝ) ^ N * (16 * Real.exp 6)) := by rw [one_div_pow]; ring
      _ ≤ 1 / ∏ k : Fin (2 * N + 4), (t + rhoPts N k) :=
          div_le_div_of_nonneg_left zero_le_one hprod_pos (le_trans hprod hden_le)
      _ ≤ t ^ N / ∏ k : Fin (2 * N + 4), (t + rhoPts N k) :=
          div_le_div_of_nonneg_right htN hprod_pos.le
  have hconst_int : IntegrableOn (fun _ : ℝ => (1 / 4 : ℝ) ^ N * (1 / (16 * Real.exp 6)))
      (Ioc a b) := integrableOn_const (by simp)
  have hle1 : ∫ _t in Ioc a b, (1 / 4 : ℝ) ^ N * (1 / (16 * Real.exp 6)) ≤
      ∫ t in Ioc a b, rhoKernel N t :=
    setIntegral_mono_on hconst_int ((integrableOn_rhoKernel N).mono_set hsub) measurableSet_Ioc hpt
  have hle2 : ∫ t in Ioc a b, rhoKernel N t ≤ rhoMass N := by
    unfold rhoMass
    exact setIntegral_mono_set (integrableOn_rhoKernel N)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact rhoKernel_nonneg ht.le)
      (Eventually.of_forall hsub)
  have hval : ∫ _t in Ioc a b, (1 / 4 : ℝ) ^ N * (1 / (16 * Real.exp 6)) =
      (1 / 4 : ℝ) ^ N * (1 / (16 * Real.exp 6 * ((N : ℝ) + 1))) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le]
    dsimp only [a, b]
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    have he : Real.exp 6 ≠ 0 := (Real.exp_pos 6).ne'
    field_simp
    ring
  linarith

public lemma rhoMass_pos (N : ℕ) : 0 < rhoMass N :=
  lt_of_lt_of_le (by positivity) (rhoMass_lower_bound N)

private lemma div_add_one_sq_lt_quarter_outside {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 / 4 ∧
      ∀ t : ℝ, 0 < t → δ ≤ |t - 1| → t / (t + 1) ^ 2 ≤ r := by
  let r : ℝ := max ((1 - δ) / (2 - δ) ^ 2) ((1 + δ) / (2 + δ) ^ 2)
  have h1m : 0 < 1 - δ := sub_pos.mpr hδ1
  have h2m : 0 < 2 - δ := by linarith
  have h2p : 0 < 2 + δ := by linarith
  have hr_nonneg : 0 ≤ r := le_trans (by positivity) (le_max_left _ _)
  have hlt1 : (1 - δ) / (2 - δ) ^ 2 < 1 / 4 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos h2m) (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have hlt2 : (1 + δ) / (2 + δ) ^ 2 < 1 / 4 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos h2p) (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  refine ⟨r, hr_nonneg, max_lt hlt1 hlt2, fun t ht hdist => ?_⟩
  rcases le_or_gt t 1 with hle | hgt
  · have ht_le : t ≤ 1 - δ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdist; linarith
    refine le_trans ?_ (le_max_left _ _)
    rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < t + 1)) (sq_pos_of_pos h2m)]
    have hprod : 0 ≤ (1 - δ - t) * (1 - t * (1 - δ)) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  · have ht_ge : 1 + δ ≤ t := by
      rw [abs_of_pos (sub_pos.mpr hgt)] at hdist; linarith
    refine le_trans ?_ (le_max_right _ _)
    rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < t + 1)) (sq_pos_of_pos h2p)]
    have hprod : 0 ≤ (t - (1 + δ)) * (t * (1 + δ) - 1) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith

private lemma rhoKernel_tail_tendsto_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun N : ℕ =>
      (∫ t in {t : ℝ | 0 < t ∧ δ ≤ |t - 1|}, rhoKernel N t) / rhoMass N)
      atTop (𝓝 0) := by
  rcases div_add_one_sq_lt_quarter_outside hδ0 hδ1 with ⟨r, hr0, hr4, hbound⟩
  let S : Set ℝ := {t : ℝ | 0 < t ∧ δ ≤ |t - 1|}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioi.inter (isClosed_le continuous_const
      (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet
  have hS_sub : S ⊆ Ioi (0 : ℝ) := fun t ht => ht.1
  have hI4_pos : 0 ≤ ∫ t in Ioi (0 : ℝ), 1 / (t + 1) ^ 4 :=
    setIntegral_nonneg measurableSet_Ioi (fun _ _ => by positivity)
  let C : ℝ := (∫ t in Ioi (0 : ℝ), 1 / (t + 1) ^ 4) * (16 * Real.exp 6)
  have hboundN : ∀ N : ℕ,
      0 ≤ (∫ t in S, rhoKernel N t) / rhoMass N ∧
      (∫ t in S, rhoKernel N t) / rhoMass N ≤ C * ((N : ℝ) + 1) * (4 * r) ^ N := by
    intro N
    have hmass_pos := rhoMass_pos N
    refine ⟨div_nonneg (setIntegral_nonneg hS_meas (fun t ht => rhoKernel_nonneg ht.1.le))
      hmass_pos.le, ?_⟩
    have hdom4 : IntegrableOn (fun t : ℝ => r ^ N * (1 / (t + 1) ^ 4)) (Ioi 0) :=
      (integrableOn_inv_add_pow zero_lt_one (by norm_num : 2 ≤ 4)).const_mul (r ^ N)
    have htail : ∫ t in S, rhoKernel N t ≤ r ^ N * ∫ t in Ioi (0 : ℝ), 1 / (t + 1) ^ 4 := by
      have h1 : ∫ t in S, rhoKernel N t ≤ ∫ t in S, r ^ N * (1 / (t + 1) ^ 4) := by
        refine setIntegral_mono_on ((integrableOn_rhoKernel N).mono_set hS_sub)
          (hdom4.mono_set hS_sub) hS_meas (fun t ht => ?_)
        calc rhoKernel N t
            ≤ (t / (t + 1) ^ 2) ^ N * (1 / (t + 1) ^ 4) := rhoKernel_le_base N ht.1
          _ ≤ r ^ N * (1 / (t + 1) ^ 4) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by have := ht.1; positivity) (hbound t ht.1 ht.2) N)
                (by positivity)
      have h2 : ∫ t in S, r ^ N * (1 / (t + 1) ^ 4) ≤
          ∫ t in Ioi (0 : ℝ), r ^ N * (1 / (t + 1) ^ 4) :=
        setIntegral_mono_set hdom4
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _; positivity)
          (Eventually.of_forall hS_sub)
      calc ∫ t in S, rhoKernel N t ≤ ∫ t in Ioi (0 : ℝ), r ^ N * (1 / (t + 1) ^ 4) :=
            le_trans h1 h2
        _ = r ^ N * ∫ t in Ioi (0 : ℝ), 1 / (t + 1) ^ 4 := integral_const_mul _ _
    have hlb := rhoMass_lower_bound N
    have hlb_pos : 0 < (1 / 4 : ℝ) ^ N * (1 / (16 * Real.exp 6 * ((N : ℝ) + 1))) := by positivity
    calc (∫ t in S, rhoKernel N t) / rhoMass N
        ≤ (r ^ N * ∫ t in Ioi (0 : ℝ), 1 / (t + 1) ^ 4) /
            ((1 / 4 : ℝ) ^ N * (1 / (16 * Real.exp 6 * ((N : ℝ) + 1)))) :=
          div_le_div₀ (by positivity) htail hlb_pos hlb
      _ = C * ((N : ℝ) + 1) * (4 * r) ^ N := by
          dsimp only [C]; rw [mul_pow, one_div_pow]; field_simp
  have h4r0 : 0 ≤ 4 * r := by linarith
  have h4r1 : 4 * r < 1 := by linarith
  have hgeom : Tendsto (fun N : ℕ => ((N : ℝ) + 1) * (4 * r) ^ N) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 h4r0 h4r1
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one h4r0 h4r1
    have h3 : Tendsto (fun N : ℕ => (N : ℝ) ^ 1 * (4 * r) ^ N + (4 * r) ^ N) atTop (𝓝 (0 + 0)) :=
      h1.add h2
    rw [add_zero] at h3
    exact h3.congr (fun N => by ring)
  have hupper : Tendsto (fun N : ℕ => C * ((N : ℝ) + 1) * (4 * r) ^ N) atTop (𝓝 0) := by
    simpa [mul_assoc] using hgeom.const_mul C
  exact squeeze_zero (fun N => (hboundN N).1) (fun N => (hboundN N).2) hupper

/-! ### Bounded Continuous Smoothing Convergence (`N → ∞`) -/

public lemma smoothed_tendsto_eval {f : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ioi 0 ×ˢ Ioi 0))
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ x > 0, ∀ y > 0, |f x y| ≤ B)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun N : ℕ =>
      (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        f (t * x) (s * y) * rhoKernel N t * rhoKernel N s) / (rhoMass N) ^ 2)
      atTop (𝓝 (f x y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont_pt : ContinuousAt (fun p : ℝ × ℝ => f (p.1 * x) (p.2 * y)) (1, 1) := by
    have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
    have hcat : ContinuousAt (fun p : ℝ × ℝ => f p.1 p.2) ((1 : ℝ) * x, (1 : ℝ) * y) := by
      simpa using hcont.continuousAt
        (hopen.mem_nhds (show (x, y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hx, hy⟩))
    have hmul : ContinuousAt (fun p : ℝ × ℝ => (p.1 * x, p.2 * y)) (1, 1) :=
      ((continuous_fst.mul continuous_const).prodMk
        (continuous_snd.mul continuous_const)).continuousAt
    exact hcat.comp (f := fun p : ℝ × ℝ => (p.1 * x, p.2 * y)) hmul
  rcases Metric.continuousAt_iff.mp hcont_pt (ε / 2) (half_pos hε) with ⟨δ0, hδ0, hclose⟩
  let δ : ℝ := min (δ0 / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ0) (by norm_num)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_lt0 : δ < δ0 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0)
  have hclose_box : ∀ t s : ℝ, |t - 1| < δ → |s - 1| < δ →
      |f (t * x) (s * y) - f x y| ≤ ε / 2 := by
    intro t s ht hs
    have hdist : dist (t, s) ((1 : ℝ), (1 : ℝ)) < δ0 := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_trans ht hδ_lt0, lt_trans hs hδ_lt0⟩
    have := hclose hdist
    simp only [Real.dist_eq, one_mul] at this
    exact this.le
  let T : Set ℝ := {t : ℝ | 0 < t ∧ δ ≤ |t - 1|}
  have hT_meas : MeasurableSet T :=
    measurableSet_Ioi.inter (isClosed_le continuous_const
      (continuous_abs.comp (continuous_id.sub continuous_const))).measurableSet
  have hT_sub : T ⊆ Ioi (0 : ℝ) := fun t ht => ht.1
  have hB1 : 0 < 4 * B + 1 := by linarith
  rcases Metric.tendsto_atTop.mp (rhoKernel_tail_tendsto_zero hδ_pos hδ_lt1)
    (ε / (2 * (4 * B + 1))) (by positivity) with ⟨N0, hN0⟩
  refine ⟨N0, fun N hN => ?_⟩
  rw [Real.dist_eq]
  have hmass_pos := rhoMass_pos N
  have hM2_pos : 0 < (rhoMass N) ^ 2 := sq_pos_of_pos hmass_pos
  have habs_diff : ∀ t > 0, ∀ s > 0, |f (t * x) (s * y) - f x y| ≤ 2 * B := fun t ht s hs => by
    calc |f (t * x) (s * y) - f x y|
        ≤ |f (t * x) (s * y)| + |f x y| := abs_sub _ _
      _ ≤ B + B := add_le_add (hbdd _ (mul_pos ht hx) _ (mul_pos hs hy)) (hbdd x hx y hy)
      _ = 2 * B := by ring
  have hinner_int : ∀ t > 0, IntegrableOn
      (fun s : ℝ => (f (t * x) (s * y) - f x y) * rhoKernel N s) (Ioi 0) := by
    intro t ht
    have hdom : IntegrableOn (fun s : ℝ => (2 * B) * rhoKernel N s) (Ioi 0) :=
      (integrableOn_rhoKernel N).const_mul (2 * B)
    have hc1 : ContinuousOn (fun s : ℝ => f (t * x) (s * y)) (Ioi 0) :=
      hcont.comp (continuousOn_const.prodMk (continuousOn_id.mul continuousOn_const))
        (fun s hs => ⟨mul_pos ht hx, mul_pos hs hy⟩)
    refine hdom.mono'
      (((hc1.sub continuousOn_const).mul (continuousOn_rhoKernel N)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rhoKernel_nonneg hs.le)]
    exact mul_le_mul_of_nonneg_right (habs_diff t ht s hs) (rhoKernel_nonneg hs.le)
  have hinner_f : ∀ t > 0, IntegrableOn
      (fun s : ℝ => f (t * x) (s * y) * rhoKernel N s) (Ioi 0) := by
    intro t ht
    have hdom : IntegrableOn (fun s : ℝ => B * rhoKernel N s) (Ioi 0) :=
      (integrableOn_rhoKernel N).const_mul B
    have hc1 : ContinuousOn (fun s : ℝ => f (t * x) (s * y)) (Ioi 0) :=
      hcont.comp (continuousOn_const.prodMk (continuousOn_id.mul continuousOn_const))
        (fun s hs => ⟨mul_pos ht hx, mul_pos hs hy⟩)
    refine hdom.mono' ((hc1.mul (continuousOn_rhoKernel N)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rhoKernel_nonneg hs.le)]
    exact mul_le_mul_of_nonneg_right (hbdd _ (mul_pos ht hx) _ (mul_pos hs hy))
      (rhoKernel_nonneg hs.le)
  have houter_const : ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
      f x y * rhoKernel N t * rhoKernel N s = f x y * (rhoMass N) ^ 2 := by
    have h1 : ∀ t : ℝ, ∫ s in Ioi (0 : ℝ), f x y * rhoKernel N t * rhoKernel N s =
        f x y * rhoKernel N t * rhoMass N := fun t => integral_const_mul _ _
    simp_rw [h1, integral_mul_const, integral_const_mul]
    unfold rhoMass
    ring
  have hdiff_eq :
      (∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
        f (t * x) (s * y) * rhoKernel N t * rhoKernel N s) / (rhoMass N) ^ 2 - f x y =
      (∫ t in Ioi (0 : ℝ), rhoKernel N t *
        ∫ s in Ioi (0 : ℝ), (f (t * x) (s * y) - f x y) * rhoKernel N s) / (rhoMass N) ^ 2 := by
    have hdiv : (f x y * (rhoMass N) ^ 2) / (rhoMass N) ^ 2 = f x y :=
      mul_div_cancel_right₀ _ hM2_pos.ne'
    conv_lhs => rw [← hdiv, ← houter_const, ← sub_div]
    congr 1
    have hint_A : IntegrableOn (fun t : ℝ => ∫ s in Ioi (0 : ℝ),
        f (t * x) (s * y) * rhoKernel N t * rhoKernel N s) (Ioi 0) := by
      have hdom : IntegrableOn (fun t : ℝ => (B * rhoMass N) * rhoKernel N t) (Ioi 0) :=
        (integrableOn_rhoKernel N).const_mul (B * rhoMass N)
      have hmeas : AEStronglyMeasurable (fun t : ℝ => ∫ s in Ioi (0 : ℝ),
          f (t * x) (s * y) * rhoKernel N t * rhoKernel N s) (volume.restrict (Ioi 0)) := by
        have hprod_cont : ContinuousOn
            (fun p : ℝ × ℝ => f (p.1 * x) (p.2 * y) * rhoKernel N p.1 * rhoKernel N p.2)
            (Ioi 0 ×ˢ Ioi 0) := by
          have h1 : ContinuousOn (fun p : ℝ × ℝ => f (p.1 * x) (p.2 * y)) (Ioi 0 ×ˢ Ioi 0) :=
            hcont.comp ((continuousOn_fst.mul continuousOn_const).prodMk
              (continuousOn_snd.mul continuousOn_const))
              (fun p hp => ⟨mul_pos hp.1 hx, mul_pos hp.2 hy⟩)
          exact (h1.mul ((continuousOn_rhoKernel N).comp continuousOn_fst (fun _ hp => hp.1))).mul
            ((continuousOn_rhoKernel N).comp continuousOn_snd (fun _ hp => hp.2))
        have hpm : AEStronglyMeasurable
            (fun p : ℝ × ℝ => f (p.1 * x) (p.2 * y) * rhoKernel N p.1 * rhoKernel N p.2)
            ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :=
          hprod_cont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
        rw [← Measure.prod_restrict (μ := volume) (ν := volume)] at hpm
        exact hpm.integral_prod_right'
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs]
      have h1 : IntegrableOn (fun s : ℝ => f (t * x) (s * y) * rhoKernel N t * rhoKernel N s)
          (Ioi 0) := by
        have hm : IntegrableOn (fun s : ℝ => rhoKernel N t * (f (t * x) (s * y) * rhoKernel N s))
            (Ioi 0) := (hinner_f t ht).const_mul (rhoKernel N t)
        exact hm.congr_fun (fun s _ => by dsimp only; ring) measurableSet_Ioi
      calc |∫ s in Ioi (0 : ℝ), f (t * x) (s * y) * rhoKernel N t * rhoKernel N s|
          ≤ ∫ s in Ioi (0 : ℝ), |f (t * x) (s * y) * rhoKernel N t * rhoKernel N s| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ s in Ioi (0 : ℝ), B * rhoKernel N t * rhoKernel N s := by
            refine setIntegral_mono_on h1.abs ((integrableOn_rhoKernel N).const_mul _)
              measurableSet_Ioi (fun s hs => ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg (rhoKernel_nonneg ht.le),
              abs_of_nonneg (rhoKernel_nonneg hs.le)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hbdd _ (mul_pos ht hx) _ (mul_pos hs hy))
                (rhoKernel_nonneg ht.le)) (rhoKernel_nonneg hs.le)
        _ = B * rhoMass N * rhoKernel N t := by rw [integral_const_mul]; unfold rhoMass; ring
    have hint_B : IntegrableOn (fun t : ℝ => ∫ s in Ioi (0 : ℝ),
        f x y * rhoKernel N t * rhoKernel N s) (Ioi 0) := by
      have h1 : ∀ t : ℝ, ∫ s in Ioi (0 : ℝ), f x y * rhoKernel N t * rhoKernel N s =
          f x y * rhoMass N * rhoKernel N t := fun t => by
        rw [integral_const_mul]; unfold rhoMass; ring
      simp_rw [h1]
      exact (integrableOn_rhoKernel N).const_mul _
    rw [← integral_sub hint_A hint_B]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have h1 : ∫ s in Ioi (0 : ℝ), f (t * x) (s * y) * rhoKernel N t * rhoKernel N s =
        rhoKernel N t * ∫ s in Ioi (0 : ℝ), f (t * x) (s * y) * rhoKernel N s := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun s _ => by ring)
    have h2 : ∫ s in Ioi (0 : ℝ), f x y * rhoKernel N t * rhoKernel N s =
        rhoKernel N t * ∫ s in Ioi (0 : ℝ), f x y * rhoKernel N s := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun s _ => by ring)
    rw [h1, h2, ← mul_sub, ← integral_sub (hinner_f t ht)
      ((integrableOn_rhoKernel N).const_mul (f x y))]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi (fun s _ => by ring)
  rw [hdiff_eq, abs_div, abs_of_pos hM2_pos]
  let tailI : ℝ := ∫ t in T, rhoKernel N t
  have htail0 : 0 ≤ tailI := setIntegral_nonneg hT_meas (fun t ht => rhoKernel_nonneg ht.1.le)
  have htail_bound : tailI / rhoMass N < ε / (2 * (4 * B + 1)) := by
    have h1 := hN0 N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg htail0 hmass_pos.le)] at h1
    exact h1
  have hinner_bd2B : ∀ t > 0,
      |∫ s in Ioi (0 : ℝ), (f (t * x) (s * y) - f x y) * rhoKernel N s| ≤
        2 * B * rhoMass N := fun t ht => by
    calc |∫ s in Ioi (0 : ℝ), (f (t * x) (s * y) - f x y) * rhoKernel N s|
        ≤ ∫ s in Ioi (0 : ℝ), |(f (t * x) (s * y) - f x y) * rhoKernel N s| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioi (0 : ℝ), (2 * B) * rhoKernel N s := by
          refine setIntegral_mono_on (hinner_int t ht).abs
            ((integrableOn_rhoKernel N).const_mul _) measurableSet_Ioi (fun s hs => ?_)
          rw [abs_mul, abs_of_nonneg (rhoKernel_nonneg hs.le)]
          exact mul_le_mul_of_nonneg_right (habs_diff t ht s hs) (rhoKernel_nonneg hs.le)
      _ = 2 * B * rhoMass N := integral_const_mul _ _
  have hinner_in : ∀ t > 0, |t - 1| < δ →
      |∫ s in Ioi (0 : ℝ), (f (t * x) (s * y) - f x y) * rhoKernel N s| ≤
        (ε / 2) * rhoMass N + 2 * B * tailI := by
    intro t ht htin
    have habs_int : IntegrableOn (fun s => |(f (t * x) (s * y) - f x y) * rhoKernel N s|) (Ioi 0) :=
      (hinner_int t ht).abs
    have hdom2B : IntegrableOn (fun s => (2 * B) * rhoKernel N s) (Ioi 0) :=
      (integrableOn_rhoKernel N).const_mul (2 * B)
    have hdomEps : IntegrableOn (fun s => (ε / 2) * rhoKernel N s) (Ioi 0) :=
      (integrableOn_rhoKernel N).const_mul (ε / 2)
    have hsplit : (Ioi (0 : ℝ) \ T) ∪ T = Ioi (0 : ℝ) := sdiff_union_of_subset hT_sub
    have hdisj : Disjoint (Ioi (0 : ℝ) \ T) T := disjoint_sdiff_self_left
    have hsub1 : Ioi (0 : ℝ) \ T ⊆ Ioi (0 : ℝ) := sdiff_subset
    have hunion : ∫ s in Ioi (0 : ℝ), |(f (t * x) (s * y) - f x y) * rhoKernel N s| =
        (∫ s in Ioi (0 : ℝ) \ T, |(f (t * x) (s * y) - f x y) * rhoKernel N s|) +
        (∫ s in T, |(f (t * x) (s * y) - f x y) * rhoKernel N s|) := by
      rw [← setIntegral_union hdisj hT_meas (habs_int.mono_set hsub1) (habs_int.mono_set hT_sub),
        hsplit]
    calc |∫ s in Ioi (0 : ℝ), (f (t * x) (s * y) - f x y) * rhoKernel N s|
        ≤ ∫ s in Ioi (0 : ℝ), |(f (t * x) (s * y) - f x y) * rhoKernel N s| :=
          abs_integral_le_integral_abs
      _ = _ := hunion
      _ ≤ (∫ s in Ioi (0 : ℝ) \ T, (ε / 2) * rhoKernel N s) +
          (∫ s in T, (2 * B) * rhoKernel N s) := by
          apply add_le_add
          · refine setIntegral_mono_on (habs_int.mono_set hsub1) (hdomEps.mono_set hsub1)
              (measurableSet_Ioi.diff hT_meas) (fun s hs => ?_)
            have hsin : |s - 1| < δ := by
              by_contra hge; push Not at hge; exact hs.2 ⟨hs.1, hge⟩
            rw [abs_mul, abs_of_nonneg (rhoKernel_nonneg hs.1.le)]
            exact mul_le_mul_of_nonneg_right (hclose_box t s htin hsin)
              (rhoKernel_nonneg hs.1.le)
          · refine setIntegral_mono_on (habs_int.mono_set hT_sub) (hdom2B.mono_set hT_sub)
              hT_meas (fun s hs => ?_)
            rw [abs_mul, abs_of_nonneg (rhoKernel_nonneg hs.1.le)]
            exact mul_le_mul_of_nonneg_right (habs_diff t ht s hs.1)
              (rhoKernel_nonneg hs.1.le)
      _ ≤ (ε / 2) * rhoMass N + 2 * B * tailI := by
          rw [integral_const_mul, integral_const_mul]
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
          exact setIntegral_mono_set (integrableOn_rhoKernel N)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                exact rhoKernel_nonneg hs.le)
            (Eventually.of_forall hsub1)
  have houter_int : IntegrableOn (fun t : ℝ => rhoKernel N t *
      ∫ s in Ioi (0 : ℝ), (f (t * x) (s * y) - f x y) * rhoKernel N s) (Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => (2 * B * rhoMass N) * rhoKernel N t) (Ioi 0) :=
      (integrableOn_rhoKernel N).const_mul (2 * B * rhoMass N)
    have hmeas : AEStronglyMeasurable (fun t : ℝ => rhoKernel N t *
        ∫ s in Ioi (0 : ℝ), (f (t * x) (s * y) - f x y) * rhoKernel N s)
        (volume.restrict (Ioi 0)) := by
      have hprod_cont : ContinuousOn
          (fun p : ℝ × ℝ => (f (p.1 * x) (p.2 * y) - f x y) * rhoKernel N p.2)
          (Ioi 0 ×ˢ Ioi 0) :=
        ((hcont.comp ((continuousOn_fst.mul continuousOn_const).prodMk
          (continuousOn_snd.mul continuousOn_const))
          (fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) =>
            ⟨mul_pos hp.1 hx, mul_pos hp.2 hy⟩)).sub continuousOn_const).mul
          ((continuousOn_rhoKernel N).comp continuousOn_snd
            (fun _ (hp : _ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) => hp.2))
      have hpm : AEStronglyMeasurable
          (fun p : ℝ × ℝ => (f (p.1 * x) (p.2 * y) - f x y) * rhoKernel N p.2)
          ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :=
        hprod_cont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
      rw [← Measure.prod_restrict (μ := volume) (ν := volume)] at hpm
      exact ((continuousOn_rhoKernel N).aestronglyMeasurable measurableSet_Ioi).mul
        hpm.integral_prod_right'
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rhoKernel_nonneg ht.le)]
    calc rhoKernel N t * |∫ s in Ioi (0 : ℝ), (f (t * x) (s * y) - f x y) * rhoKernel N s|
        ≤ rhoKernel N t * (2 * B * rhoMass N) :=
          mul_le_mul_of_nonneg_left (hinner_bd2B t ht) (rhoKernel_nonneg ht.le)
      _ = 2 * B * rhoMass N * rhoKernel N t := by ring
  have hnum_le : |∫ t in Ioi (0 : ℝ), rhoKernel N t *
        ∫ s in Ioi (0 : ℝ), (f (t * x) (s * y) - f x y) * rhoKernel N s| ≤
      (ε / 2) * (rhoMass N) ^ 2 + 4 * B * tailI * rhoMass N := by
    have hsplit : (Ioi (0 : ℝ) \ T) ∪ T = Ioi (0 : ℝ) := sdiff_union_of_subset hT_sub
    have hdisj : Disjoint (Ioi (0 : ℝ) \ T) T := disjoint_sdiff_self_left
    have hsub1 : Ioi (0 : ℝ) \ T ⊆ Ioi (0 : ℝ) := sdiff_subset
    have houter_abs : IntegrableOn (fun t => |rhoKernel N t *
        ∫ s in Ioi (0 : ℝ), (f (t * x) (s * y) - f x y) * rhoKernel N s|) (Ioi 0) :=
      houter_int.abs
    have hdom_in : IntegrableOn
        (fun t => ((ε / 2) * rhoMass N + 2 * B * tailI) * rhoKernel N t) (Ioi 0) :=
      (integrableOn_rhoKernel N).const_mul _
    have hdom_out : IntegrableOn (fun t => (2 * B * rhoMass N) * rhoKernel N t) (Ioi 0) :=
      (integrableOn_rhoKernel N).const_mul _
    have hunion : ∫ t in Ioi (0 : ℝ), |rhoKernel N t *
          ∫ s in Ioi (0 : ℝ), (f (t * x) (s * y) - f x y) * rhoKernel N s| =
        (∫ t in Ioi (0 : ℝ) \ T, |rhoKernel N t *
          ∫ s in Ioi (0 : ℝ), (f (t * x) (s * y) - f x y) * rhoKernel N s|) +
        (∫ t in T, |rhoKernel N t *
          ∫ s in Ioi (0 : ℝ), (f (t * x) (s * y) - f x y) * rhoKernel N s|) := by
      rw [← setIntegral_union hdisj hT_meas (houter_abs.mono_set hsub1)
        (houter_abs.mono_set hT_sub), hsplit]
    calc |∫ t in Ioi (0 : ℝ), rhoKernel N t *
            ∫ s in Ioi (0 : ℝ), (f (t * x) (s * y) - f x y) * rhoKernel N s|
        ≤ ∫ t in Ioi (0 : ℝ), |rhoKernel N t *
            ∫ s in Ioi (0 : ℝ), (f (t * x) (s * y) - f x y) * rhoKernel N s| :=
          abs_integral_le_integral_abs
      _ = _ := hunion
      _ ≤ (∫ t in Ioi (0 : ℝ) \ T, ((ε / 2) * rhoMass N + 2 * B * tailI) * rhoKernel N t) +
          (∫ t in T, (2 * B * rhoMass N) * rhoKernel N t) := by
          apply add_le_add
          · refine setIntegral_mono_on (houter_abs.mono_set hsub1) (hdom_in.mono_set hsub1)
              (measurableSet_Ioi.diff hT_meas) (fun t ht => ?_)
            have htin : |t - 1| < δ := by
              by_contra hge; push Not at hge; exact ht.2 ⟨ht.1, hge⟩
            rw [abs_mul, abs_of_nonneg (rhoKernel_nonneg ht.1.le), mul_comm]
            exact mul_le_mul_of_nonneg_right (hinner_in t ht.1 htin) (rhoKernel_nonneg ht.1.le)
          · refine setIntegral_mono_on (houter_abs.mono_set hT_sub) (hdom_out.mono_set hT_sub)
              hT_meas (fun t ht => ?_)
            rw [abs_mul, abs_of_nonneg (rhoKernel_nonneg ht.1.le), mul_comm]
            exact mul_le_mul_of_nonneg_right (hinner_bd2B t ht.1) (rhoKernel_nonneg ht.1.le)
      _ ≤ ((ε / 2) * rhoMass N + 2 * B * tailI) * rhoMass N +
          (2 * B * rhoMass N) * tailI := by
          rw [integral_const_mul, integral_const_mul]
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
          exact setIntegral_mono_set (integrableOn_rhoKernel N)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                exact rhoKernel_nonneg ht.le)
            (Eventually.of_forall hsub1)
      _ = (ε / 2) * (rhoMass N) ^ 2 + 4 * B * tailI * rhoMass N := by ring
  calc |∫ t in Ioi (0 : ℝ), rhoKernel N t *
          ∫ s in Ioi (0 : ℝ), (f (t * x) (s * y) - f x y) * rhoKernel N s| / (rhoMass N) ^ 2
      ≤ ((ε / 2) * (rhoMass N) ^ 2 + 4 * B * tailI * rhoMass N) / (rhoMass N) ^ 2 :=
        div_le_div_of_nonneg_right hnum_le hM2_pos.le
    _ = ε / 2 + 4 * B * (tailI / rhoMass N) := by field_simp
    _ < ε / 2 + (4 * B + 1) * (ε / (2 * (4 * B + 1))) := by
        have h1 : 4 * B * (tailI / rhoMass N) ≤ (4 * B + 1) * (tailI / rhoMass N) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg htail0 hmass_pos.le)
        have h2 : (4 * B + 1) * (tailI / rhoMass N) < (4 * B + 1) * (ε / (2 * (4 * B + 1))) :=
          mul_lt_mul_of_pos_left htail_bound hB1
        linarith
    _ = ε := by field_simp; ring

end Papers.arxiv_2507_04015
