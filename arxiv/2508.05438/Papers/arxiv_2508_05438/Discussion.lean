module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikael de la Salle, "Random walk on
   hyperbolic groups and proper powers", arXiv:2508.05438v1, https://arxiv.org/abs/2508.05438v1.
   Original paper copyright (c) 2025 Mikael de la Salle, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Amenable.Elementary
public import PaperLib.GroupTheory.Amenable.Kesten
public import PaperLib.Topology.GeodesicQuasiIsometry
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Papers.arxiv_2508_05438.MainTheorem
import TauCeti.GroupTheory.LyndonLength.FreeGroup

/-!
# Section 3: Discussion of Hypotheses, Witnesses, and Boundary Counterexample

This module formalizes all mathematical assertions in Section 3 (`\label{sec:discussion}`) of
Mikael de la Salle's paper `arXiv:2508.05438`, together with a non-degenerate hyperbolic witness
verifying joint satisfiability of Theorem 0.1's hypotheses and a compiling counterexample to the
literal $\log n$ formula in Lemma 2.1 at $n = 1$:

- **§3.1 (Hypotheses on $\mu$)**:
  - `Papers.arxiv_2508_05438.walkLaw_real_mulRandomWalk_isProperPower_le_of_aperiodic`: extends
    Theorem 0.1 from $\mu(1) > 0$ to any aperiodic symmetric finitely supported generating measure
    ($\exists m$ odd with $\mu^{* m}(1) > 0$).
- **§3.2 (Hyperbolicity hypothesis)**:
  - `Papers.arxiv_2508_05438.walkLaw_real_mulRandomWalk_isProperPower_le_of_hasFoelnerSets`:
    Theorem 0.1 holds trivially on any amenable group (since $\rho = 1$).
  - `Papers.arxiv_2508_05438.amenable_nonHyperbolic_witness`: $\mathbb{Z}^2$
    (`Multiplicative (ℤ × ℤ)`) is an amenable non-hyperbolic group.
  - `Papers.arxiv_2508_05438.isProperPower_of_isOfFinOrder`: every torsion element is a proper
    power ($g^k = 1 \implies g = g^{k+1}$).
  - `tendsto_walkLaw_real_mulRandomWalk_isProperPower_rpow_eq_one_of_torsion_by_amenable`:
    if $G$ has a normal torsion subgroup $\Lambda$ with amenable quotient $G / \Lambda$, then
    $\lim_{n \to \infty} \mathbf{P}(g_n \text{ is a proper power})^{1/n} = 1$.
- **Non-vacuity & Boundary counterexample witness**:
  - `Papers.arxiv_2508_05438.lazyUniformFreeWalk2` and
    `Papers.arxiv_2508_05438.nondegenerate_hyperbolic_walk_witness`: verifies all hypotheses of
    Theorem 0.1 jointly on `FreeGroup (Fin 2)` with strict spectral gap $0 < \rho < 1$.
  - `Papers.arxiv_2508_05438.counterexample_lem_geodesic1_at_one`: compiling counterexample on
    `FreeGroup (Fin 2)` showing that literal $\lfloor C \log n \rfloor$ in Lemma 2.1 fails at
    $n = 1$ (see `README.md#formalization-notes` and `WalkSplicingMulti.lean`).

## Source correspondence

- `RW_hyperbolic.tex` (`arXiv:2508.05438`):
  - Section 3.1 (`Hypotheses on μ`):
    `walkLaw_real_mulRandomWalk_isProperPower_le_of_aperiodic`
  - Section 3.2 (`Hyperbolicity hypothesis`):
    `walkLaw_real_mulRandomWalk_isProperPower_le_of_hasFoelnerSets`,
    `amenable_nonHyperbolic_witness`, `isProperPower_of_isOfFinOrder`,
    `tendsto_walkLaw_real_mulRandomWalk_isProperPower_rpow_eq_one_of_torsion_by_amenable`
  - Lemma 2.1 (`\label{lem:geodesic1}`) $n = 1$ edge case:
    `counterexample_lem_geodesic1_at_one`
-/

public section

namespace Papers.arxiv_2508_05438

open Filter Finset MeasureTheory MonoidAlgebra Set Topology
open scoped Pointwise

section AperiodicExtension

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
private lemma coeff_mul_ge_of_nonneg {μ ν : ℝ[G]}
    (hμ : ∀ x, 0 ≤ μ.coeff x) (hν : ∀ x, 0 ≤ ν.coeff x) (a b : G) :
    μ.coeff a * ν.coeff b ≤ (μ * ν).coeff (a * b) := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  by_cases ha : a ∈ μ.coeff.support
  · by_cases hb : b ∈ ν.coeff.support
    · have hinner : μ.coeff a * ν.coeff b ≤
          ∑ y ∈ ν.coeff.support, if a * y = a * b then μ.coeff a * ν.coeff y else 0 := by
        have h1 := Finset.single_le_sum
          (f := fun y : G ↦ if a * y = a * b then μ.coeff a * ν.coeff y else 0)
          (fun y _ ↦ by
            split_ifs
            · exact mul_nonneg (hμ a) (hν y)
            · exact le_rfl) hb
        simpa using h1
      have houter := Finset.single_le_sum
        (f := fun x : G ↦ ∑ y ∈ ν.coeff.support,
          if x * y = a * b then μ.coeff x * ν.coeff y else 0)
        (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by
          split_ifs
          · exact mul_nonneg (hμ x) (hν y)
          · exact le_rfl) ha
      exact hinner.trans (by simpa [Finsupp.sum] using houter)
    · rw [Finsupp.notMem_support_iff.mp hb, mul_zero]
      exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by
        dsimp only
        split_ifs
        · exact mul_nonneg (hμ x) (hν y)
        · exact le_rfl
  · rw [Finsupp.notMem_support_iff.mp ha, zero_mul]
    exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by
      dsimp only
      split_ifs
      · exact mul_nonneg (hμ x) (hν y)
      · exact le_rfl

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
private lemma mul_mem_support_pow_two {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) {a b : G}
    (ha : a ∈ μ.coeff.support) (hb : b ∈ μ.coeff.support) :
    a * b ∈ (μ ^ 2).coeff.support := by
  rw [Finsupp.mem_support_iff, sq]
  have hpos : 0 < μ.coeff a * μ.coeff b :=
    mul_pos (hμ.coeff_pos_of_mem_support ha) (hμ.coeff_pos_of_mem_support hb)
  exact (hpos.trans_le (coeff_mul_ge_of_nonneg hμ.coeff_nonneg hμ.coeff_nonneg a b)).ne'

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
private lemma finWordProd_even_mem_closure_pow_two {μ : ℝ[G]} (hμ : μ.IsSymmetricProb)
    (r : ℕ) (w : Fin (2 * r) → μ.coeff.support) :
    finWordProd (fun i ↦ (w i).1) ∈ Subgroup.closure ((μ ^ 2).coeff.support : Set G) := by
  induction r with
  | zero =>
    rw [finWordProd_def]
    have hnil : List.ofFn (fun i : Fin (2 * 0) ↦ (w i).1) = [] :=
      List.eq_nil_of_length_eq_zero (by simp)
    rw [hnil, List.prod_nil]
    exact Subgroup.one_mem _
  | succ r ih =>
    have hsplit : finWordProd (fun i : Fin (2 * (r + 1)) ↦ (w i).1) =
        finWordProd (fun i : Fin (2 * r) ↦ (w ⟨i.1, by omega⟩).1) *
          ((w ⟨2 * r, by omega⟩).1 * (w ⟨2 * r + 1, by omega⟩).1) := by
      have h1 := finWordProd_succ (n := 2 * r + 1) (fun i ↦ (w ⟨i.1, by omega⟩).1)
      have h2 := finWordProd_succ (n := 2 * r) (fun i ↦ (w ⟨i.1, by omega⟩).1)
      have heq0 : finWordProd (fun i : Fin (2 * (r + 1)) ↦ (w i).1) =
          finWordProd (fun i : Fin (2 * r + 2) ↦ (w ⟨i.1, by omega⟩).1) := by
        rw [finWordProd_def, finWordProd_def]
        congr 1
      rw [heq0, h1]
      simp only [Fin.val_castSucc, Fin.val_last] at h2 ⊢
      rw [h2, mul_assoc]
    rw [hsplit]
    exact Subgroup.mul_mem _ (ih fun i ↦ w ⟨i.1, by omega⟩)
      (Subgroup.subset_closure (mul_mem_support_pow_two hμ (w _).2 (w _).2))

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
private lemma closure_support_pow_two_eq_top_of_aperiodic {μ : ℝ[G]} (hμ : μ.IsSymmetricProb)
    (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤)
    (haper : ∃ m : ℕ, Odd m ∧ 0 < (μ ^ m).coeff 1) :
    Subgroup.closure ((μ ^ 2).coeff.support : Set G) = ⊤ := by
  classical
  obtain ⟨m, ⟨r, rfl⟩, hm_pos⟩ := haper
  have hne : (μ ^ (2 * r + 1)).coeff 1 ≠ 0 := hm_pos.ne'
  rw [coeff_pow_eq_sum_fin] at hne
  have hne_fin : (Finset.univ.filter fun w : Fin (2 * r + 1) → μ.coeff.support ↦
      finWordProd (fun i ↦ (w i).1) = 1).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hne (by simp [hemp])
  obtain ⟨w, hw⟩ := hne_fin
  have hprod1 : finWordProd (fun i : Fin (2 * r + 1) ↦ (w i).1) = 1 := (Finset.mem_filter.mp hw).2
  rw [finWordProd_succ] at hprod1
  set a : G := (w (Fin.last (2 * r))).1
  have ha_supp : a ∈ μ.coeff.support := (w (Fin.last (2 * r))).2
  have hpref_mem : finWordProd (fun i : Fin (2 * r) ↦ (w i.castSucc).1) ∈
      Subgroup.closure ((μ ^ 2).coeff.support : Set G) :=
    finWordProd_even_mem_closure_pow_two hμ r fun i ↦ w i.castSucc
  have ha_mem : a ∈ Subgroup.closure ((μ ^ 2).coeff.support : Set G) := by
    have ha_eq : a = (finWordProd (fun i : Fin (2 * r) ↦ (w i.castSucc).1))⁻¹ := by
      calc a = (finWordProd (fun i : Fin (2 * r) ↦ (w i.castSucc).1))⁻¹ *
            (finWordProd (fun i : Fin (2 * r) ↦ (w i.castSucc).1) * a) := by group
        _ = (finWordProd (fun i : Fin (2 * r) ↦ (w i.castSucc).1))⁻¹ := by rw [hprod1, mul_one]
    rw [ha_eq]
    exact Subgroup.inv_mem _ hpref_mem
  rw [eq_top_iff, ← hgen, Subgroup.closure_le]
  intro s hs
  have ha_inv_supp : a⁻¹ ∈ μ.coeff.support := hμ.inv_mem_support_iff.mpr ha_supp
  have hprod_mem : a⁻¹ * s ∈ Subgroup.closure ((μ ^ 2).coeff.support : Set G) :=
    Subgroup.subset_closure (mul_mem_support_pow_two hμ ha_inv_supp hs)
  have hs_eq : s = a * (a⁻¹ * s) := by group
  rw [hs_eq]
  exact Subgroup.mul_mem _ ha_mem hprod_mem

/-- **Section 3.1 (Aperiodic Extension of Theorem 0.1)**: the hypothesis $\mu(1) > 0$ in Theorem 0.1
can be relaxed to aperiodicity ($\exists m$ odd with $\mu^{* m}(1) > 0$). -/
theorem walkLaw_real_mulRandomWalk_isProperPower_le_of_aperiodic
    (hG : TauCeti.IsWordHyperbolicGroup G) {μ : ℝ[G]} (hμ : μ.IsSymmetricProb)
    (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤)
    (haper : ∃ m : ℕ, Odd m ∧ 0 < (μ ^ m).coeff 1) :
    ∃ P : Polynomial ℝ, (∀ n : ℕ, 0 ≤ P.eval (n : ℝ)) ∧
      ∀ n : ℕ,
        (walkLaw μ).real {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω n)} ≤
          P.eval (n : ℝ) * ‖markovAlgHom μ‖ ^ n := by
  classical
  let _ : Countable G := countable_of_closure_support_eq_top hgen
  have hμ2 : (μ ^ 2).IsSymmetricProb := hμ.pow 2
  have h1_sq : (1 : G) ∈ (μ ^ 2).coeff.support := by
    obtain ⟨s, hs⟩ := hμ.support_nonempty
    simpa using mul_mem_support_pow_two hμ hs (hμ.inv_mem_support_iff.mpr hs)
  have hgen_sq : Subgroup.closure ((μ ^ 2).coeff.support : Set G) = ⊤ :=
    closure_support_pow_two_eq_top_of_aperiodic hμ hgen haper
  obtain ⟨P₂, _, hP₂⟩ := walkLaw_real_mulRandomWalk_isProperPower_le hG hμ2 h1_sq hgen_sq
  let P_abs : Polynomial ℝ := ∑ i ∈ P₂.support, Polynomial.C |P₂.coeff i| * Polynomial.X ^ i
  have hPabs_eval : ∀ x : ℝ, P_abs.eval x = ∑ i ∈ P₂.support, |P₂.coeff i| * x ^ i := fun x ↦ by
    dsimp only [P_abs]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  have hP₂_le_abs : ∀ x : ℝ, 0 ≤ x → P₂.eval x ≤ P_abs.eval x := fun x hx ↦ by
    rw [Polynomial.eval_eq_sum, hPabs_eval]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hx i)
  have hPabs_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ P_abs.eval x := fun x hx ↦ by
    rw [hPabs_eval]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hx i)
  have hPabs_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → P_abs.eval x ≤ P_abs.eval y := fun hx hxy ↦ by
    rw [hPabs_eval, hPabs_eval]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy i) (abs_nonneg _)
  obtain ⟨m, ⟨r, rfl⟩, hm_pos⟩ := haper
  set c : ℝ := (μ ^ (2 * r + 1)).coeff 1
  have hc_pos : 0 < c := hm_pos
  have hρ_pos : 0 < ‖markovAlgHom μ‖ := (norm_markovAlgHom_pos_and_le_one hμ).1
  have hρ_le : ‖markovAlgHom μ‖ ≤ 1 := (norm_markovAlgHom_pos_and_le_one hμ).2
  have hnorm_sq : ‖markovAlgHom (μ ^ 2)‖ ≤ ‖markovAlgHom μ‖ ^ 2 := by
    rw [map_pow, sq, sq]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  let P : Polynomial ℝ :=
    Polynomial.C (c⁻¹ + 1) * P_abs.comp (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℝ))
  have hP_eval : ∀ n : ℕ, P.eval (n : ℝ) = (c⁻¹ + 1) * P_abs.eval ((n : ℝ) + ((r + 1 : ℕ) : ℝ)) :=
    fun n ↦ by simp [P, Polynomial.eval_comp]
  have hP_nn : ∀ n : ℕ, 0 ≤ P.eval (n : ℝ) := fun n ↦ by
    rw [hP_eval]
    exact mul_nonneg (by positivity) (hPabs_nn _ (by positivity))
  have heven_bound : ∀ k : ℕ,
      (walkLaw μ).real {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω (2 * k))} ≤
        P_abs.eval (k : ℝ) * ‖markovAlgHom μ‖ ^ (2 * k) := by
    intro k
    have hlaw_eq :
        (walkLaw μ).real {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω (2 * k))} =
          (walkLaw (μ ^ 2)).real {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω k)} := by
      change (walkLaw μ).real
          {ω : ℕ → G | Group.mulRandomWalk ω (2 * k) ∈ {x : G | Group.IsProperPower x}} =
        (walkLaw (μ ^ 2)).real
          {ω : ℕ → G | Group.mulRandomWalk ω k ∈ {x : G | Group.IsProperPower x}}
      rw [walkLaw_real_mulRandomWalk_mem hμ (2 * k), walkLaw_real_mulRandomWalk_mem hμ2 k,
        ← pow_mul]
    rw [hlaw_eq]
    have h1 := hP₂ k
    have h2 : P₂.eval (k : ℝ) * ‖markovAlgHom (μ ^ 2)‖ ^ k ≤
        P_abs.eval (k : ℝ) * (‖markovAlgHom μ‖ ^ 2) ^ k :=
      mul_le_mul (hP₂_le_abs (k : ℝ) (Nat.cast_nonneg k))
        (pow_le_pow_left₀ (norm_nonneg _) hnorm_sq k) (pow_nonneg (norm_nonneg _) k)
        (hPabs_nn _ (Nat.cast_nonneg k))
    rw [← pow_mul] at h2
    exact h1.trans h2
  refine ⟨P, hP_nn, fun n ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, rfl⟩
  · have hn_eq : n = 2 * k := by omega
    subst hn_eq
    have h1 := heven_bound k
    have hle_P : P_abs.eval (k : ℝ) ≤ P.eval ((2 * k : ℕ) : ℝ) := by
      rw [hP_eval]
      have hm1 : P_abs.eval (k : ℝ) ≤ P_abs.eval (((2 * k : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ)) :=
        hPabs_mono (Nat.cast_nonneg k) (by push_cast; linarith)
      have hc1 : (1 : ℝ) ≤ c⁻¹ + 1 := by linarith [inv_nonneg.mpr hc_pos.le]
      calc P_abs.eval (k : ℝ) = 1 * P_abs.eval (k : ℝ) := (one_mul _).symm
        _ ≤ (c⁻¹ + 1) * P_abs.eval (((2 * k : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ)) :=
            mul_le_mul hc1 hm1 (hPabs_nn _ (Nat.cast_nonneg k)) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right hle_P (pow_nonneg hρ_pos.le _))
  · have hpad :
        c * (walkLaw μ).real
            {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω (2 * k + 1))} ≤
          (walkLaw μ).real
            {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω (2 * (k + r + 1)))} := by
      change c * (walkLaw μ).real
            {ω : ℕ → G | Group.mulRandomWalk ω (2 * k + 1) ∈ {x : G | Group.IsProperPower x}} ≤
          (walkLaw μ).real
            {ω : ℕ → G | Group.mulRandomWalk ω (2 * (k + r + 1)) ∈
              {x : G | Group.IsProperPower x}}
      rw [walkLaw_real_mulRandomWalk_mem hμ (2 * k + 1),
        walkLaw_real_mulRandomWalk_mem hμ (2 * (k + r + 1)), Finset.mul_sum]
      have hmul_step : ∀ x : G, (μ ^ (2 * k + 1)).coeff x * c ≤
          (μ ^ (2 * (k + r + 1))).coeff x := fun x ↦ by
        have hexp : 2 * (k + r + 1) = (2 * k + 1) + (2 * r + 1) := by omega
        have h := coeff_mul_ge_of_nonneg (hμ.pow (2 * k + 1)).coeff_nonneg
          (hμ.pow (2 * r + 1)).coeff_nonneg x 1
        rw [mul_one, ← pow_add, ← hexp] at h
        exact h
      have hsub :
          (μ ^ (2 * k + 1)).coeff.support.filter (fun x ↦ x ∈ {y : G | Group.IsProperPower y}) ⊆
            (μ ^ (2 * (k + r + 1))).coeff.support.filter
              (fun x ↦ x ∈ {y : G | Group.IsProperPower y}) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨?_, hx.2⟩
        rw [Finsupp.mem_support_iff]
        have hpos_x : 0 < (μ ^ (2 * k + 1)).coeff x :=
          (hμ.pow (2 * k + 1)).coeff_pos_of_mem_support hx.1
        exact (mul_pos hpos_x hc_pos |>.trans_le (hmul_step x)).ne'
      refine (Finset.sum_le_sum fun x _ ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ (hμ.pow _).coeff_nonneg x)
      rw [mul_comm c]
      exact hmul_step x
    have hdiv :
        (walkLaw μ).real {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω (2 * k + 1))} ≤
          c⁻¹ * (walkLaw μ).real
            {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω (2 * (k + r + 1)))} := by
      calc (walkLaw μ).real {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω (2 * k + 1))}
          = c⁻¹ * (c * (walkLaw μ).real
              {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω (2 * k + 1))}) := by
            rw [inv_mul_cancel_left₀ hc_pos.ne']
        _ ≤ c⁻¹ * (walkLaw μ).real
              {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω (2 * (k + r + 1)))} :=
            mul_le_mul_of_nonneg_left hpad (inv_nonneg.mpr hc_pos.le)
    have h2 := heven_bound (k + r + 1)
    have hρ_dec : ‖markovAlgHom μ‖ ^ (2 * (k + r + 1)) ≤ ‖markovAlgHom μ‖ ^ (2 * k + 1) :=
      pow_le_pow_of_le_one hρ_pos.le hρ_le (by omega)
    have hP_mono : c⁻¹ * P_abs.eval ((k + r + 1 : ℕ) : ℝ) ≤ P.eval ((2 * k + 1 : ℕ) : ℝ) := by
      rw [hP_eval]
      have hm1 : P_abs.eval ((k + r + 1 : ℕ) : ℝ) ≤
          P_abs.eval (((2 * k + 1 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ)) :=
        hPabs_mono (Nat.cast_nonneg _) (by push_cast; linarith)
      exact mul_le_mul (by linarith) hm1 (hPabs_nn _ (Nat.cast_nonneg _)) (by positivity)
    calc (walkLaw μ).real {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω (2 * k + 1))}
        ≤ c⁻¹ * (P_abs.eval ((k + r + 1 : ℕ) : ℝ) * ‖markovAlgHom μ‖ ^ (2 * (k + r + 1))) :=
          hdiv.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_pos.le))
      _ = (c⁻¹ * P_abs.eval ((k + r + 1 : ℕ) : ℝ)) * ‖markovAlgHom μ‖ ^ (2 * (k + r + 1)) := by
          ring
      _ ≤ P.eval ((2 * k + 1 : ℕ) : ℝ) * ‖markovAlgHom μ‖ ^ (2 * k + 1) :=
          mul_le_mul hP_mono hρ_dec (pow_nonneg hρ_pos.le _) (hP_nn _)

end AperiodicExtension

section HyperbolicityDiscussion

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- **Section 3.2 (Amenable Case)**: whenever $G$ is amenable, $\rho = \lVert M_\mu \rVert = 1$,
so Theorem 0.1 holds trivially with the constant polynomial $P = 1$. -/
theorem walkLaw_real_mulRandomWalk_isProperPower_le_of_hasFoelnerSets
    (hG : TauCeti.HasFoelnerSets G) {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) :
    ∃ P : Polynomial ℝ, (∀ n : ℕ, 0 ≤ P.eval (n : ℝ)) ∧
      ∀ n : ℕ,
        (walkLaw μ).real {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω n)} ≤
          P.eval (n : ℝ) * ‖markovAlgHom μ‖ ^ n := by
  let _ : IsProbabilityMeasure (walkLaw μ) := isProbabilityMeasure_walkLaw hμ
  have hρ1 : ‖markovAlgHom μ‖ = 1 := hμ.norm_markovAlgHom_eq_one_of_hasFoelnerSets hG
  refine ⟨1, fun _ ↦ by norm_num, fun n ↦ ?_⟩
  rw [Polynomial.eval_one, hρ1, one_pow, mul_one]
  exact MeasureTheory.measureReal_le_one

/-- **Section 3.2 (Amenable Non-Hyperbolic Witness)**: $\mathbb{Z}^2$ is amenable (as an abelian
group) yet not Gromov-hyperbolic. -/
theorem amenable_nonHyperbolic_witness :
    TauCeti.HasFoelnerSets (Multiplicative (ℤ × ℤ)) ∧
      ¬ TauCeti.IsWordHyperbolicGroup (Multiplicative (ℤ × ℤ)) :=
  ⟨(Group.IsElementaryAmenable.of_commGroup (G := Multiplicative (ℤ × ℤ))).hasFoelnerSets,
    TauCeti.not_isWordHyperbolicGroup_multiplicative_int_prod⟩

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
/-- **Section 3.2 (Torsion Elements Are Proper Powers)**: if $g \in G$ has finite order
($g^k = 1$ with $k \ge 1$), then $g = g^{k + 1}$ is a proper power. -/
theorem isProperPower_of_isOfFinOrder {g : G} (hg : IsOfFinOrder g) :
    Group.IsProperPower g := by
  rw [isOfFinOrder_iff_pow_eq_one] at hg
  obtain ⟨k, hk_pos, hgk⟩ := hg
  refine Group.isProperPower_iff.mpr ⟨g, k + 1, by omega, ?_⟩
  rw [pow_succ, hgk, one_mul]

/-- **Section 3.2 (Torsion-by-Amenable Groups)**: if $G$ has a normal torsion subgroup $\Lambda$
such that $G / \Lambda$ is amenable, then for any symmetric finitely supported probability measure
$\mu$ with $1 \in \mathrm{supp}(\mu)$,
$$\lim_{n \to \infty} \mathbf{P}(g_n \text{ is a proper power})^{1/n} = 1.$$ -/
theorem tendsto_walkLaw_real_mulRandomWalk_isProperPower_rpow_eq_one_of_torsion_by_amenable
    (Λ : Subgroup G) [Λ.Normal] (hΛ_tor : ∀ x ∈ Λ, IsOfFinOrder x)
    (hQ_amen : TauCeti.HasFoelnerSets (G ⧸ Λ))
    {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) (h1 : (1 : G) ∈ μ.coeff.support) [Countable G] :
    Tendsto
      (fun n : ℕ ↦
        ((walkLaw μ).real {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω n)}) ^
          ((n : ℝ)⁻¹))
      atTop (𝓝 1) := by
  classical
  let _ : MeasurableSpace (G ⧸ Λ) := ⊤
  let _ : DiscreteMeasurableSpace (G ⧸ Λ) := ⟨fun _ ↦ trivial⟩
  let _ : IsProbabilityMeasure (walkLaw μ) := isProbabilityMeasure_walkLaw hμ
  let q : G →* G ⧸ Λ := QuotientGroup.mk' Λ
  let ν : ℝ[G ⧸ Λ] := MonoidAlgebra.mapDomainRingHom ℝ q μ
  have hν_coeff : ∀ (f : ℝ[G]) (y : G ⧸ Λ),
      (MonoidAlgebra.mapDomainRingHom ℝ q f).coeff y =
        ∑ x ∈ f.coeff.support with q x = y, f.coeff x := by
    intro f y
    change (Finsupp.mapDomain q f.coeff) y = _
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    simp only [Finsupp.single_apply]
    rw [Finsupp.sum]
    have hsum : ∑ x ∈ f.coeff.support, (if q x = y then f.coeff x else 0) =
        ∑ x ∈ f.coeff.support with q x = y, f.coeff x := (Finset.sum_filter _ _).symm
    exact hsum
  have hν_symm : ν.IsSymmetricProb := by
    rw [MonoidAlgebra.isSymmetricProb_iff]
    refine ⟨fun y ↦ ?_, ?_, fun y ↦ ?_⟩
    · rw [hν_coeff]
      exact Finset.sum_nonneg fun x _ ↦ hμ.coeff_nonneg x
    · have hsum_all : ν.coeff.sum (fun _ r ↦ r) = μ.coeff.sum (fun _ r ↦ r) := by
        change (Finsupp.mapDomain q μ.coeff).sum (fun _ a ↦ a) = μ.coeff.sum (fun _ a ↦ a)
        exact Finsupp.sum_mapDomain_index_addMonoidHom (fun _ ↦ AddMonoidHom.id ℝ)
      rw [hsum_all]
      exact (MonoidAlgebra.isSymmetricProb_iff.mp hμ).2.1
    · rw [hν_coeff, hν_coeff]
      refine Finset.sum_bij (fun x _ ↦ x⁻¹) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hμ.inv_mem_support_iff.mpr hx.1, by rw [map_inv, hx.2, inv_inv]⟩
      · intro x₁ _ x₂ _ h; exact inv_injective h
      · intro x hx
        rw [Finset.mem_filter] at hx
        exact ⟨x⁻¹, Finset.mem_filter.mpr ⟨hμ.inv_mem_support_iff.mpr hx.1, by
          rw [map_inv, hx.2]⟩, inv_inv x⟩
      · intro x _; exact (hμ.coeff_inv x).symm
  have hν1 : (1 : G ⧸ Λ) ∈ ν.coeff.support := by
    rw [Finsupp.mem_support_iff, hν_coeff]
    have hpos : 0 < μ.coeff 1 := hμ.coeff_pos_of_mem_support h1
    have hmem1 : (1 : G) ∈ μ.coeff.support.filter (fun x ↦ q x = 1) :=
      Finset.mem_filter.mpr ⟨h1, map_one q⟩
    have hle := Finset.single_le_sum (f := fun x : G ↦ μ.coeff x)
      (fun x _ ↦ hμ.coeff_nonneg x) hmem1
    exact (hpos.trans_le hle).ne'
  have hρ_ν : ‖markovAlgHom ν‖ = 1 := hν_symm.norm_markovAlgHom_eq_one_of_hasFoelnerSets hQ_amen
  have hlower_lim : Tendsto (fun n : ℕ ↦ (ν.returnProb n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa [hρ_ν] using tendsto_returnProb_rpow hν_symm hν1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hret_le : ν.returnProb n ≤
        (walkLaw μ).real {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω n)} := by
      have hpow_map : ν ^ n = MonoidAlgebra.mapDomainRingHom ℝ q (μ ^ n) :=
        (map_pow (MonoidAlgebra.mapDomainRingHom ℝ q) μ n).symm
      rw [MonoidAlgebra.returnProb_apply, hpow_map, hν_coeff]
      have hsub_Λ : (μ ^ n).coeff.support.filter (fun x ↦ q x = 1) ⊆
          (μ ^ n).coeff.support.filter (fun x ↦ x ∈ {y : G | Group.IsProperPower y}) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨hx.1, ?_⟩
        have hxΛ : x ∈ Λ := (QuotientGroup.eq_one_iff x).mp hx.2
        exact isProperPower_of_isOfFinOrder (hΛ_tor x hxΛ)
      change ∑ x ∈ (μ ^ n).coeff.support with q x = 1, (μ ^ n).coeff x ≤
        (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω n ∈ {y : G | Group.IsProperPower y}}
      rw [walkLaw_real_mulRandomWalk_mem hμ n {y : G | Group.IsProperPower y}]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_Λ fun x _ _ ↦ (hμ.pow n).coeff_nonneg x
    exact Real.rpow_le_rpow (hν_symm.returnProb_nonneg n) hret_le (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hle1 : (walkLaw μ).real {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω n)} ≤ 1 :=
      MeasureTheory.measureReal_le_one
    exact (Real.rpow_le_rpow MeasureTheory.measureReal_nonneg hle1 (by positivity)).trans
      (by simp)

end HyperbolicityDiscussion

section FreeGroupWitnessAndErratumCounterexample

/-- The lazy uniform symmetric walk $\mu = \tfrac{1}{2} \delta_1 + \tfrac{1}{2} \mu_{\mathrm{unif}}$
on the free group $F_2 = \mathrm{FreeGroup}(\mathrm{Fin}\ 2)$. -/
noncomputable def lazyUniformFreeWalk2 : ℝ[FreeGroup (Fin 2)] :=
  (1 / 2 : ℝ) • (1 : ℝ[FreeGroup (Fin 2)]) + (1 / 2 : ℝ) • uniformFreeWalk (Fin 2)

/-- Definitional unfolding of `lazyUniformFreeWalk2`. -/
theorem lazyUniformFreeWalk2_def :
    lazyUniformFreeWalk2 =
      (1 / 2 : ℝ) • (1 : ℝ[FreeGroup (Fin 2)]) + (1 / 2 : ℝ) • uniformFreeWalk (Fin 2) := by rfl

private lemma coeff_lazyUniformFreeWalk2 (g : FreeGroup (Fin 2)) :
    lazyUniformFreeWalk2.coeff g =
      (1 / 2 : ℝ) * (if g = 1 then 1 else 0) + (1 / 2 : ℝ) * (uniformFreeWalk (Fin 2)).coeff g := by
  classical
  rw [lazyUniformFreeWalk2_def, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul,
    MonoidAlgebra.coeff_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  simp only [eq_comm]

private lemma isWordHyperbolicGroup_freeGroup_fin_two :
    TauCeti.IsWordHyperbolicGroup (FreeGroup (Fin 2)) := by
  classical
  let P := FreeGroup.basisGenerators (Fin 2)
  let S₀ : Set (FreeGroup (Fin 2)) := Set.range P.val
  let S : Set (FreeGroup (Fin 2)) := {1} ∪ S₀ ∪ S₀⁻¹
  have hS_fin : S.Finite :=
    ((Set.finite_singleton 1).union (Set.finite_range P.val)).union (Set.finite_range P.val).inv
  have hS_one : (1 : FreeGroup (Fin 2)) ∈ S := Or.inl (Or.inl rfl)
  have hS_inv : S⁻¹ = S := by
    ext g
    simp only [S, Set.mem_inv, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl (by simpa using h))
      · exact Or.inr h
      · exact Or.inl (Or.inr (by simpa using h))
    · rintro ((rfl | h) | h)
      · exact Or.inl (Or.inl inv_one)
      · exact Or.inr (by simpa using h)
      · exact Or.inl (Or.inr h)
  have hS_gen : Subgroup.closure S = ⊤ := by
    rw [eq_top_iff, ← P.closure_eq_top, Subgroup.closure_le]
    intro g hg
    exact Subgroup.subset_closure (Or.inl (Or.inr hg))
  have hS : Group.IsFiniteSymmGenSet S := ⟨hS_fin, hS_one, hS_inv, hS_gen⟩
  have hgraph_eq : SimpleGraph.mulCayley S = SimpleGraph.mulCayley S₀ := by
    ext u v
    simp only [SimpleGraph.mulCayley_adj, S, Set.mem_union, Set.mem_singleton_iff, Set.mem_inv]
    constructor
    · rintro ⟨hne, (((h1 | h1) | h1) | ((h2 | h2) | h2))⟩
      · exact (hne (inv_mul_eq_one.mp h1)).elim
      · exact ⟨hne, Or.inl h1⟩
      · exact ⟨hne, Or.inr (by simpa [mul_inv_rev] using h1)⟩
      · exact (hne (inv_mul_eq_one.mp h2).symm).elim
      · exact ⟨hne, Or.inr h2⟩
      · exact ⟨hne, Or.inl (by simpa [mul_inv_rev] using h2)⟩
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, Or.inl (Or.inl (Or.inr h))⟩
      · exact ⟨hne, Or.inr (Or.inl (Or.inr h))⟩
  have : Fact (SimpleGraph.mulCayley S₀).Connected :=
    ⟨SimpleGraph.mulCayley_connected_iff.mpr P.closure_eq_top⟩
  have : Fact (SimpleGraph.mulCayley S).Connected :=
    ⟨SimpleGraph.mulCayley_connected_iff.mpr hS_gen⟩
  have hgp_eq : ∀ o' x' y' : (SimpleGraph.mulCayley S₀).WithGraphDist,
      Metric.gromovProduct o' x' y' =
        (List.commonPrefixLength (o'.toVert⁻¹ * x'.toVert).toWord
          (o'.toVert⁻¹ * y'.toVert).toWord : ℝ) := by
    intro o' x' y'
    set u := o'.toVert⁻¹ * x'.toVert
    set v := o'.toVert⁻¹ * y'.toVert
    have huv : u⁻¹ * v = x'.toVert⁻¹ * y'.toVert := by dsimp only [u, v]; group
    have hnorm := FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength u v
    rw [huv] at hnorm
    have hd : ∀ a b : (SimpleGraph.mulCayley S₀).WithGraphDist,
        dist a b = ((a.toVert⁻¹ * b.toVert).norm : ℝ) := fun a b ↦ by
      have hdist := P.dist_mulCayley a.toVert b.toVert
      rw [P.mulCayley_def] at hdist
      rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def, hdist,
        FreeGroup.wordLength_basisGenerators]
    rw [Metric.gromovProduct_eq, hd o' x', hd o' y', hd x' y']
    have hreal : ((u.norm : ℝ) + (v.norm : ℝ) - ((x'.toVert⁻¹ * y'.toVert).norm : ℝ)) =
        2 * (List.commonPrefixLength u.toWord v.toWord : ℝ) := by
      exact_mod_cast (by omega : (u.norm : ℤ) + (v.norm : ℤ) -
        ((x'.toVert⁻¹ * y'.toVert).norm : ℤ) =
        2 * (List.commonPrefixLength u.toWord v.toWord : ℤ))
    linarith
  have hhyp₀ : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S₀).toUnitMetricGraph.Point := by
    refine SimpleGraph.isGromovHyperbolic_withGraphDist_iff_toUnitMetricGraph.mp ⟨0, le_rfl, ?_⟩
    intro w x y z
    rw [hgp_eq w x y, hgp_eq w y z, hgp_eq w x z, sub_zero]
    exact_mod_cast List.min_commonPrefixLength_le (w.toVert⁻¹ * x.toVert).toWord
      (w.toVert⁻¹ * y.toVert).toWord (w.toVert⁻¹ * z.toVert).toWord
  have hhyp : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := by
    have htrans : ∀ {G₁ G₂ : SimpleGraph (FreeGroup (Fin 2))} (h : G₁ = G₂)
        [Fact G₁.Connected] [Fact G₂.Connected],
        Metric.IsGromovHyperbolic G₁.toUnitMetricGraph.Point →
        Metric.IsGromovHyperbolic G₂.toUnitMetricGraph.Point := by
      intro G₁ G₂ h _ _ hH; subst h; exact hH
    exact htrans hgraph_eq.symm hhyp₀
  exact (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mpr hhyp

/-- **Non-Degenerate Witness for Theorem 0.1**: on `FreeGroup (Fin 2)` (with the discrete
measurable space $\top$), `lazyUniformFreeWalk2` jointly satisfies every hypothesis of Theorem 0.1
(`IsWordHyperbolicGroup`, `IsSymmetricProb`, `1 ∈ supp`, generating support) with strict spectral
gap $0 < \rho < 1$. -/
theorem nondegenerate_hyperbolic_walk_witness :
    let _ : MeasurableSpace (FreeGroup (Fin 2)) := ⊤
    let _ : DiscreteMeasurableSpace (FreeGroup (Fin 2)) := ⟨fun _ ↦ trivial⟩
    TauCeti.IsWordHyperbolicGroup (FreeGroup (Fin 2)) ∧
      lazyUniformFreeWalk2.IsSymmetricProb ∧
      (1 : FreeGroup (Fin 2)) ∈ lazyUniformFreeWalk2.coeff.support ∧
      Subgroup.closure (lazyUniformFreeWalk2.coeff.support : Set (FreeGroup (Fin 2))) = ⊤ ∧
      0 < ‖markovAlgHom lazyUniformFreeWalk2‖ ∧
      ‖markovAlgHom lazyUniformFreeWalk2‖ < 1 := by
  classical
  let _ : MeasurableSpace (FreeGroup (Fin 2)) := ⊤
  let _ : DiscreteMeasurableSpace (FreeGroup (Fin 2)) := ⟨fun _ ↦ trivial⟩
  have hu : (uniformFreeWalk (Fin 2)).IsSymmetricProb := isSymmetricProb_uniformFreeWalk (Fin 2)
  have h1_not_u : (1 : FreeGroup (Fin 2)) ∉ (uniformFreeWalk (Fin 2)).coeff.support := by
    rw [mem_support_uniformFreeWalk_iff]
    rintro ⟨a, h | h⟩
    · exact FreeGroup.of_ne_one a h.symm
    · exact FreeGroup.of_ne_one a (inv_eq_one.mp h.symm)
  have hsymm : lazyUniformFreeWalk2.IsSymmetricProb := by
    rw [MonoidAlgebra.isSymmetricProb_iff]
    refine ⟨fun g ↦ ?_, ?_, fun g ↦ ?_⟩
    · rw [coeff_lazyUniformFreeWalk2]
      have h1 : (0 : ℝ) ≤ if g = 1 then 1 else 0 := by split_ifs <;> norm_num
      exact add_nonneg (mul_nonneg (by norm_num) h1) (mul_nonneg (by norm_num) (hu.coeff_nonneg g))
    · rw [Finsupp.sum]
      have hsupp_eq : lazyUniformFreeWalk2.coeff.support =
          insert 1 (uniformFreeWalk (Fin 2)).coeff.support := by
        ext g
        simp only [Finsupp.mem_support_iff, Finset.mem_insert, coeff_lazyUniformFreeWalk2]
        constructor
        · intro hne
          by_cases hg1 : g = 1
          · exact Or.inl hg1
          · right
            intro h0
            exact hne (by simp [hg1, h0])
        · rintro (rfl | hgu)
          · have h0 : (uniformFreeWalk (Fin 2)).coeff 1 = 0 :=
              Finsupp.notMem_support_iff.mp h1_not_u
            simp [h0]
          · have hpos : 0 < (uniformFreeWalk (Fin 2)).coeff g :=
              hu.coeff_pos_of_mem_support (Finsupp.mem_support_iff.mpr hgu)
            have h1nn : (0 : ℝ) ≤ if g = 1 then 1 else 0 := by split_ifs <;> norm_num
            linarith
      rw [hsupp_eq, Finset.sum_insert h1_not_u]
      have hval1 : lazyUniformFreeWalk2.coeff 1 = 1 / 2 := by
        rw [coeff_lazyUniformFreeWalk2, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          Finsupp.notMem_support_iff.mp h1_not_u]
        ring
      have hsum_u : ∑ g ∈ (uniformFreeWalk (Fin 2)).coeff.support,
          lazyUniformFreeWalk2.coeff g = 1 / 2 := by
        have hcongr : ∑ g ∈ (uniformFreeWalk (Fin 2)).coeff.support,
              lazyUniformFreeWalk2.coeff g =
            ∑ g ∈ (uniformFreeWalk (Fin 2)).coeff.support,
              (1 / 2 : ℝ) * (uniformFreeWalk (Fin 2)).coeff g := by
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hg1 : g ≠ 1 := fun heq ↦ h1_not_u (heq ▸ hg)
          rw [coeff_lazyUniformFreeWalk2, ite_eq_right_iff.mpr (fun h ↦ (hg1 h).elim),
            mul_zero, zero_add]
        rw [hcongr, ← Finset.mul_sum, hu.sum_support_coeff, mul_one]
      rw [hval1, hsum_u]; norm_num
    · rw [coeff_lazyUniformFreeWalk2, coeff_lazyUniformFreeWalk2, hu.coeff_inv g]
      simp only [inv_eq_one]
  have h1_mem : (1 : FreeGroup (Fin 2)) ∈ lazyUniformFreeWalk2.coeff.support := by
    rw [Finsupp.mem_support_iff, coeff_lazyUniformFreeWalk2,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Finsupp.notMem_support_iff.mp h1_not_u]
    norm_num
  have hgen :
      Subgroup.closure (lazyUniformFreeWalk2.coeff.support : Set (FreeGroup (Fin 2))) = ⊤ := by
    rw [eq_top_iff, ← closure_support_uniformFreeWalk (Fin 2), Subgroup.closure_le]
    intro g hg
    refine Subgroup.subset_closure ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff, coeff_lazyUniformFreeWalk2]
    have hpos : 0 < (uniformFreeWalk (Fin 2)).coeff g := hu.coeff_pos_of_mem_support hg
    have h1nn : (0 : ℝ) ≤ if g = 1 then 1 else 0 := by split_ifs <;> norm_num
    linarith
  have hρ_lt : ‖markovAlgHom lazyUniformFreeWalk2‖ < 1 := by
    have hmap : markovAlgHom lazyUniformFreeWalk2 =
        (1 / 2 : ℝ) • (1 : ContinuousLinearMap (RingHom.id ℝ) _ _) +
          (1 / 2 : ℝ) • markovAlgHom (uniformFreeWalk (Fin 2)) := by
      rw [lazyUniformFreeWalk2_def, map_add, map_smul, map_smul, map_one]
    rw [hmap]
    have hlt := norm_markovAlgHom_uniformFreeWalk_lt_one (Fin 2)
    have h1 : ‖(1 / 2 : ℝ) • (1 : ContinuousLinearMap (RingHom.id ℝ)
          (Lp ℝ 2 (Measure.count : Measure (FreeGroup (Fin 2))))
          (Lp ℝ 2 (Measure.count : Measure (FreeGroup (Fin 2))))) +
        (1 / 2 : ℝ) • markovAlgHom (uniformFreeWalk (Fin 2))‖ ≤
        (1 / 2 : ℝ) * ‖(1 : ContinuousLinearMap (RingHom.id ℝ)
          (Lp ℝ 2 (Measure.count : Measure (FreeGroup (Fin 2))))
          (Lp ℝ 2 (Measure.count : Measure (FreeGroup (Fin 2)))))‖ +
        (1 / 2 : ℝ) * ‖markovAlgHom (uniformFreeWalk (Fin 2))‖ := by
      calc _ ≤ ‖(1 / 2 : ℝ) • (1 : ContinuousLinearMap (RingHom.id ℝ) _ _)‖ +
              ‖(1 / 2 : ℝ) • markovAlgHom (uniformFreeWalk (Fin 2))‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖(1 : ContinuousLinearMap (RingHom.id ℝ) _ _)‖ +
              (1 / 2 : ℝ) * ‖markovAlgHom (uniformFreeWalk (Fin 2))‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hone_le : ‖(1 : ContinuousLinearMap (RingHom.id ℝ)
        (Lp ℝ 2 (Measure.count : Measure (FreeGroup (Fin 2))))
        (Lp ℝ 2 (Measure.count : Measure (FreeGroup (Fin 2)))))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    linarith
  exact ⟨isWordHyperbolicGroup_freeGroup_fin_two, hsymm, h1_mem, hgen,
    (norm_markovAlgHom_pos_and_le_one hsymm).1, hρ_lt⟩

/-- **Erratum Counterexample for Lemma 2.1 (`\label{lem:geodesic1}`) at $n = 1$**: under all
standing assumptions of `arXiv:2508.05438` ($G = F_2$, $\mu = \text{lazyUniformFreeWalk2}$),
taking $K = 2$, $k = 2$, $h_1 = a$, $h_2 = a^{-1}$ satisfies $|h_1|_S + |h_2|_S \le |h_1 h_2|_S +
2$, yet at $n = 1$ (where $\log 1 = 0$) the literal right-hand side vanishes identically while
$\mathbf{P}(g_1 = h_1 h_2) = 1/2 > 0$. -/
theorem counterexample_lem_geodesic1_at_one :
    let _ : MeasurableSpace (FreeGroup (Fin 2)) := ⊤
    let μ := lazyUniformFreeWalk2
    let S : Set (FreeGroup (Fin 2)) := (μ.coeff.support : Set (FreeGroup (Fin 2)))
    let h : Fin 2 → FreeGroup (Fin 2) := ![FreeGroup.of (0 : Fin 2), (FreeGroup.of (0 : Fin 2))⁻¹]
    TauCeti.IsWordHyperbolicGroup (FreeGroup (Fin 2)) ∧
      μ.IsSymmetricProb ∧
      (1 : FreeGroup (Fin 2)) ∈ μ.coeff.support ∧
      Subgroup.closure S = ⊤ ∧
      (∑ i : Fin 2, (Group.cayleyWordLength S (h i) : ℝ)) ≤
        (Group.cayleyWordLength S (finWordProd h) : ℝ) + 2 ∧
      ∀ (P : Polynomial ℝ) (C : ℝ),
        P.eval (1 : ℝ) *
            ∑ m ∈ compositionsFin 2 (1 + ⌊C * Real.log (1 : ℝ)⌋₊),
              ∏ i : Fin 2, (walkLaw μ).real {ω | Group.mulRandomWalk ω (m i) = h i} <
          (walkLaw μ).real {ω | Group.mulRandomWalk ω 1 = finWordProd h} := by
  classical
  let _ : MeasurableSpace (FreeGroup (Fin 2)) := ⊤
  let _ : DiscreteMeasurableSpace (FreeGroup (Fin 2)) := ⟨fun _ ↦ trivial⟩
  obtain ⟨hHyp, hμ, h1, hgen, _, _⟩ := nondegenerate_hyperbolic_walk_witness
  let _ : Countable (FreeGroup (Fin 2)) := countable_of_closure_support_eq_top hgen
  let μ := lazyUniformFreeWalk2
  let S : Set (FreeGroup (Fin 2)) := (μ.coeff.support : Set (FreeGroup (Fin 2)))
  let a : FreeGroup (Fin 2) := FreeGroup.of (0 : Fin 2)
  let h : Fin 2 → FreeGroup (Fin 2) := ![a, a⁻¹]
  have hS : Group.IsFiniteSymmGenSet S :=
    ⟨μ.coeff.support.finite_toSet, h1, by
      ext g
      simp only [S, Set.mem_inv, Finset.mem_coe, Finsupp.mem_support_iff]
      rw [hμ.coeff_inv g], hgen⟩
  have ha_mem : a ∈ S := by
    rw [Finset.mem_coe, Finsupp.mem_support_iff, coeff_lazyUniformFreeWalk2]
    have ha_u : a ∈ (uniformFreeWalk (Fin 2)).coeff.support :=
      (mem_support_uniformFreeWalk_iff a).mpr ⟨0, Or.inl rfl⟩
    have hpos : 0 < (uniformFreeWalk (Fin 2)).coeff a :=
      (isSymmetricProb_uniformFreeWalk (Fin 2)).coeff_pos_of_mem_support ha_u
    have h1nn : (0 : ℝ) ≤ if a = 1 then 1 else 0 := by split_ifs <;> norm_num
    linarith
  have hainv_mem : a⁻¹ ∈ S := by
    have : a⁻¹ ∈ S⁻¹ := by simpa [Set.mem_inv] using ha_mem
    rwa [hS.2.2.1] at this
  have hprod : finWordProd h = 1 := by
    simp [finWordProd_def, h, List.ofFn_succ]
  have hlen_a : Group.cayleyWordLength S a ≤ 1 := by
    have hball : a ∈ Group.cayleyBall S 1 := by
      rw [Group.cayleyBall_one]; exact ha_mem
    exact hS.cayleyWordLength_le_iff.mpr hball
  have hlen_ainv : Group.cayleyWordLength S a⁻¹ ≤ 1 := by
    have hball : a⁻¹ ∈ Group.cayleyBall S 1 := by
      rw [Group.cayleyBall_one]; exact hainv_mem
    exact hS.cayleyWordLength_le_iff.mpr hball
  have hquasi : (∑ i : Fin 2, (Group.cayleyWordLength S (h i) : ℝ)) ≤
      (Group.cayleyWordLength S (finWordProd h) : ℝ) + 2 := by
    rw [Fin.sum_univ_two, hprod, Group.cayleyWordLength_one, Nat.cast_zero]
    change (Group.cayleyWordLength S a : ℝ) + (Group.cayleyWordLength S a⁻¹ : ℝ) ≤ 0 + 2
    have h1r : (Group.cayleyWordLength S a : ℝ) ≤ 1 := by exact_mod_cast hlen_a
    have h2r : (Group.cayleyWordLength S a⁻¹ : ℝ) ≤ 1 := by exact_mod_cast hlen_ainv
    linarith
  refine ⟨hHyp, hμ, h1, hgen, hquasi, fun P C ↦ ?_⟩
  have hlog1 : 1 + ⌊C * Real.log (1 : ℝ)⌋₊ = 1 := by simp
  rw [hlog1, hprod, walkLaw_real_mulRandomWalk_eq hμ 1 1, pow_one]
  have hzero_sum : ∑ m ∈ compositionsFin 2 1,
      ∏ i : Fin 2, (walkLaw μ).real {ω | Group.mulRandomWalk ω (m i) = h i} = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hsum1 : m 0 + m 1 = 1 := by
      have := mem_compositionsFin.mp hm
      simpa [Fin.sum_univ_two] using this
    rw [Fin.prod_univ_two]
    have ha_ne1 : a ≠ 1 := FreeGroup.of_ne_one 0
    have hainv_ne1 : a⁻¹ ≠ 1 := inv_ne_one.mpr ha_ne1
    have hcases : m 0 = 0 ∨ m 1 = 0 := by omega
    rcases hcases with hm0 | hm1
    · rw [hm0, walkLaw_real_mulRandomWalk_eq hμ 0 (h 0), pow_zero]
      change ((1 : ℝ[FreeGroup (Fin 2)]).coeff a) * _ = 0
      rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne ha_ne1,
        zero_mul]
    · rw [hm1, walkLaw_real_mulRandomWalk_eq hμ 0 (h 1), pow_zero]
      change _ * ((1 : ℝ[FreeGroup (Fin 2)]).coeff a⁻¹) = 0
      rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hainv_ne1,
        mul_zero]
  rw [hzero_sum, mul_zero]
  exact hμ.coeff_pos_of_mem_support h1

end FreeGroupWitnessAndErratumCounterexample

end Papers.arxiv_2508_05438
