module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Puhalskii, "On tightness and exponential
   tightness in generalised Jackson networks", arXiv:2511.00873,
   https://arxiv.org/abs/2511.00873. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00873.Model
public import Papers.arxiv_2511_00873.PhaseShift

/-!
# Resolvent Net-Input Identity and Lemma `\ref{le:hatbound}` Discrepancies and Repairs

This module formalizes `\eqref{eq:25}`, `\eqref{eq:11}`, and the $1/K$ counterexamples and
repairs for `\eqref{eq:4}` and `\eqref{eq:10}` in Lemma `\ref{le:hatbound}` from A. Puhalskii,
*"On tightness and exponential tightness in generalised Jackson networks"* (`arXiv:2511.00873`,
`\label{sec:aux-results}`):

1. **Resolvent net-input identity (`\eqref{eq:25}`)**: `hatP_mulVec_centeredQ_sub_eq` proves
   $\hat{P}(\overline{Q}(b) - \overline{Q}(a)) = \hat{P}(\overline{A}(b) - \overline{A}(a)) +
   \sum_{l=1}^K \hat{P}(\overline{\Phi}_l(D_l(b)) - \overline{\Phi}_l(D_l(a))) -
   (\overline{D}(b) - \overline{D}(a))$.
2. **Repaired `\eqref{eq:4}` and `\eqref{eq:10}` (`hatArr_sup_bound_repaired`,
   `hatRoute_sup_bound_repaired`)**: dividing the Perron--Frobenius threshold
   $\frac{\breve v \hat u}{\hat v \hat r}$ by the station count $K$ yields a valid union bound.
3. **Counterexamples to the unscaled union bounds in `\eqref{eq:4}` and the proof of `\eqref{eq:10}`
   (`counterexample_eq4`, `counterexample_eq10`)**: for $K = 2$ with $\hat r = 2$ and
   $v = (1, 1)$, `counterexample_eq4` instantiates the substochastic arrival-routing primitives
   $(P, A)$ (which embed as the arrival marginal of any stationary subcritical GJN with
   $\mu > (1, 3)$) so the right-hand side of `\eqref{eq:4}` vanishes while its left-hand side has
   probability $\ge 1/400$; `counterexample_eq10` sets $B_0(s) = s$ to refute the intermediate
   $B_l(-s) \ge -s$-relaxed proof step (`arxiv.tex`, lines 718--731, where $D_l(-s)$ is replaced by
   $S_l(-s)$) and the unscaled $B_l(s) \le s$ union bound.
4. **Verbatim proof of `\eqref{eq:11}` (`centeredDep_sup_bound_eq11`)**.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_00873

private lemma isSubstochastic_and_resolv_2x2 {P U : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j ≤ 1) (hU : ∀ i j, 0 ≤ U i j)
    (hinv : (1 - P) * U = 1) : P.IsSubstochasticRouting ∧ P.jacksonResolv = Uᵀ := by
  refine ⟨⟨hP, hrow, realSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg hP hinv hU⟩, ?_⟩
  rw [Matrix.jacksonResolv_def]
  exact Matrix.inv_eq_left_inv <| by
    simpa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one] using
      congr_arg Matrix.transpose hinv

private lemma arrival_delayed_const {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω} {v₀ d : ℝ≥0}
    (h0 : T 0 ω = v₀) (hs : ∀ i, T (i + 1) ω = d) :
    ∀ n : ℕ, arrival T (n + 1) ω = v₀ + (n : ℝ≥0) * d := fun n ↦ by
  induction n with
  | zero => simp [arrival_def, h0]
  | succ n ih => rw [arrival_succ, ih, hs n]; push_cast; ring

private lemma renewalCountNat_delayed_const {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    {v₀ d t : ℝ≥0} (h0 : T 0 ω = v₀) (hs : ∀ i, T (i + 1) ω = d) (hd : 0 < d) {k : ℕ}
    (hlo : ∀ j, k = j + 1 → (v₀ : ℝ) + (j : ℝ) * (d : ℝ) ≤ (t : ℝ))
    (hhi : (t : ℝ) < (v₀ : ℝ) + (k : ℝ) * (d : ℝ)) : renewalCountNat T t ω = k := by
  have hne : Tendsto (fun n ↦ arrival T n ω) atTop atTop := (tendsto_add_atTop_iff_nat 1).mp <|
    tendsto_atTop_mono (fun n ↦ by rw [arrival_delayed_const h0 hs n]; exact le_add_self)
      (Tendsto.atTop_mul_const hd (tendsto_natCast_atTop_atTop (R := ℝ≥0)))
  rw [renewalCountNat_eq_iff hne]
  refine ⟨?_, by rw [arrival_delayed_const h0 hs k, ← NNReal.coe_lt_coe]; push_cast; exact hhi⟩
  rcases k with _ | j
  · simp
  · rw [arrival_delayed_const h0 hs j, ← NNReal.coe_le_coe]; push_cast; exact hlo j rfl

private lemma renewalCountNat_delayed_one_eq_one {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hs : ∀ i, T (i + 1) ω = (1 : ℝ≥0)) (h0 : (T 0 ω : ℝ) < 1 / 20) :
    renewalCountNat T (1 / 20 : ℝ≥0) ω = 1 :=
  renewalCountNat_delayed_const (d := 1) rfl hs one_pos
    (fun j hj ↦ by rw [show j = 0 by omega]; push_cast; linarith)
    (by push_cast; linarith [(T 0 ω).coe_nonneg])

section ResolventNetInputIdentity

/-- Resolvent net-input identity: multiplying centered queue increments
$\overline{Q}(b) - \overline{Q}(a)$ by $\hat{P} = (I - P^\top)^{-1}$ cancels the factor
$I - P^\top$ on $\overline{D}(b) - \overline{D}(a)$. -/
theorem hatP_mulVec_centeredQ_sub_eq {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P) (a b : ℝ≥0) (ω : Ω) :
    (net.routingMatrix P).jacksonResolv *ᵥ
        (fun k ↦ net.centeredQ P k b ω - net.centeredQ P k a ω) =
      (net.routingMatrix P).jacksonResolv *ᵥ
          (fun k ↦ net.centeredArr P k b ω - net.centeredArr P k a ω) +
        (∑ l : Fin K, (net.routingMatrix P).jacksonResolv *ᵥ
          (fun k ↦ net.centeredRoute P l k (net.D l b ω) ω -
            net.centeredRoute P l k (net.D l a ω) ω)) -
        fun k ↦ net.centeredDep P k b ω - net.centeredDep P k a ω := by
  let dA : Fin K → ℝ := fun k ↦ net.centeredArr P k b ω - net.centeredArr P k a ω
  let dR : Fin K → Fin K → ℝ := fun l k ↦
    net.centeredRoute P l k (net.D l b ω) ω - net.centeredRoute P l k (net.D l a ω) ω
  let dD : Fin K → ℝ := fun k ↦ net.centeredDep P k b ω - net.centeredDep P k a ω
  have hdecomp : (fun k ↦ net.centeredQ P k b ω - net.centeredQ P k a ω) =
      dA + (∑ l : Fin K, dR l) - (1 - (net.routingMatrix P)ᵀ) *ᵥ dD := by
    ext k
    rw [net.centeredQ_sub_eq_netInputIncrement P a b ω k]
    simp only [GeneralizedJacksonNetwork.netInputIncrement_def, Pi.sub_apply, Pi.add_apply,
      Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
      Matrix.transpose_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, dA, dR, dD]
    ring
  have hsum_mv : (net.routingMatrix P).jacksonResolv *ᵥ (∑ l : Fin K, dR l) =
      ∑ l : Fin K, (net.routingMatrix P).jacksonResolv *ᵥ dR l := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hdecomp, Matrix.mulVec_sub, Matrix.mulVec_add, hsum_mv, Matrix.mulVec_mulVec,
    hnet.isSubstochasticRouting.jacksonResolv_mul_one_sub_transpose, Matrix.one_mulVec]

end ResolventNetInputIdentity

section HatBoundErrata

private lemma exists_coord_of_perron_lt {K : ℕ} [NeZero K] {P : Matrix (Fin K) (Fin K) ℝ}
    {r : ℝ} (hr : 0 < r) {v : Fin K → ℝ} (hv_nn : ∀ k, 0 ≤ v k)
    (hS : (Finset.univ.filter fun k : Fin K ↦ 0 < v k).Nonempty)
    (hv_eig : P.jacksonResolvᵀ *ᵥ v = r • v) {u α : Fin K → ℝ≥0} {x : Fin K → ℝ} {t : ℝ≥0}
    (h : ∀ k : Fin K, (u k : ℝ) < (P.jacksonResolv *ᵥ x) k - (α k : ℝ) * (t : ℝ)) :
    let S := Finset.univ.filter fun k : Fin K ↦ 0 < v k
    let thr := (S.inf' hS v * S.sup' hS fun k ↦ (u k : ℝ)) /
      ((K : ℝ) * Finset.univ.sup' Finset.univ_nonempty v * r)
    0 ≤ thr ∧ ∃ k : Fin K, thr < x k - (α k : ℝ) * (t : ℝ) / r := by
  intro S thr
  set hat_u := S.sup' hS fun k ↦ (u k : ℝ)
  set hat_v := Finset.univ.sup' Finset.univ_nonempty v
  set breve_v := S.inf' hS v
  have ⟨k₀, hk₀⟩ := hS
  have hbreve_pos : 0 < breve_v :=
    (Finset.lt_inf'_iff hS).mpr fun _ hk ↦ (Finset.mem_filter.mp hk).2
  have hhatv_pos : 0 < hat_v :=
    ((Finset.mem_filter.mp hk₀).2).trans_le (Finset.le_sup' v (Finset.mem_univ k₀))
  have hhatu_nn : 0 ≤ hat_u := (u k₀).coe_nonneg.trans (Finset.le_sup' (fun k ↦ (u k : ℝ)) hk₀)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
  refine ⟨by positivity, ?_⟩
  have hdot : ∑ k : Fin K, v k * (P.jacksonResolv *ᵥ x) k = r * ∑ k : Fin K, v k * x k := by
    calc ∑ k : Fin K, v k * (P.jacksonResolv *ᵥ x) k
        = ∑ j : Fin K, (∑ k : Fin K, P.jacksonResolvᵀ j k * v k) * x j := by
          simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by
              rw [Matrix.transpose_apply]; ring
      _ = r * ∑ j : Fin K, v j * x j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have := congr_fun hv_eig j; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply,
            smul_eq_mul] at this; rw [this]; ring
  have hsum_eq : ∑ k : Fin K, v k * (r * x k - (α k : ℝ) * (t : ℝ)) =
      ∑ k : Fin K, v k * ((P.jacksonResolv *ᵥ x) k - (α k : ℝ) * (t : ℝ)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, mul_comm _ r, mul_assoc,
      ← Finset.mul_sum, hdot]
  have hsum_lt : breve_v * hat_u < ∑ k : Fin K, v k * (r * x k - (α k : ℝ) * (t : ℝ)) := by
    obtain ⟨k₁, hk₁, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun k ↦ (u k : ℝ))
    have hbh : breve_v * hat_u ≤ ∑ k : Fin K, v k * (u k : ℝ) :=
      calc breve_v * hat_u = breve_v * (u k₁ : ℝ) := by dsimp only [hat_u]; rw [hmax]
        _ ≤ v k₁ * (u k₁ : ℝ) :=
            mul_le_mul_of_nonneg_right (Finset.inf'_le v hk₁) (u k₁).coe_nonneg
        _ ≤ ∑ k : Fin K, v k * (u k : ℝ) := Finset.single_le_sum
            (fun k _ ↦ mul_nonneg (hv_nn k) (u k).coe_nonneg) (Finset.mem_univ k₁)
    exact hbh.trans_lt (hsum_eq ▸ Finset.sum_lt_sum
      (fun k _ ↦ mul_le_mul_of_nonneg_left (h k).le (hv_nn k))
      ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left (h k₀) (Finset.mem_filter.mp hk₀).2⟩)
  obtain ⟨k, hk⟩ : ∃ k : Fin K, (breve_v * hat_u) / (K : ℝ) <
      v k * (r * x k - (α k : ℝ) * (t : ℝ)) := by
    by_contra hall; push Not at hall
    have hle := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hall k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hK_pos.ne'] at hle; linarith
  have hrhs_pos : 0 < r * x k - (α k : ℝ) * (t : ℝ) := by
    by_contra hle; push Not at hle
    exact (mul_nonpos_of_nonneg_of_nonpos (hv_nn k) hle).not_gt
      ((div_nonneg (mul_nonneg hbreve_pos.le hhatu_nn) hK_pos.le).trans_lt hk)
  have hk_hat := hk.trans_le
    (mul_le_mul_of_nonneg_right (Finset.le_sup' v (Finset.mem_univ k)) hrhs_pos.le)
  refine ⟨k, ?_⟩
  have hdiv := (div_lt_iff₀ (mul_pos hhatv_pos hr)).mpr
    (show (breve_v * hat_u) / (K : ℝ) < (x k - (α k : ℝ) * (t : ℝ) / r) * (hat_v * r) by
      have : (x k - (α k : ℝ) * (t : ℝ) / r) * (hat_v * r) =
          hat_v * (r * x k - (α k : ℝ) * (t : ℝ)) := by field_simp [hr.ne']
      linarith)
  rwa [div_div, ← mul_assoc] at hdiv

/-- Sharp $1/K$ repaired arrival maximal union bound: dividing the Perron--Frobenius
threshold by the station count $K$ yields a valid union bound on the simultaneous supremum event for
any nonexplosive renewal arrival processes. -/
theorem hatArr_sup_bound_repaired {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Matrix (Fin K) (Fin K) ℝ} {r : ℝ} (hr : 0 < r) {v : Fin K → ℝ}
    (hv_nn : ∀ k, 0 ≤ v k) (hS : (Finset.univ.filter fun k : Fin K ↦ 0 < v k).Nonempty)
    (hv_eig : P.jacksonResolvᵀ *ᵥ v = r • v) {arrGap : Fin K → ℕ → Ω → ℝ≥0} {lam : Fin K → ℝ}
    (hlam : ∀ k, 0 ≤ lam k)
    (hnonexp : ∀ k, ∀ᵐ ω ∂μ, Tendsto (fun n ↦ arrival (arrGap k) n ω) atTop atTop)
    (u α : Fin K → ℝ≥0) :
    let S := Finset.univ.filter fun k : Fin K ↦ 0 < v k
    let hat_u := S.sup' hS fun k ↦ (u k : ℝ)
    let hat_v := Finset.univ.sup' Finset.univ_nonempty v
    let breve_v := S.inf' hS v
    μ {ω | ∃ s : ℝ≥0, ∀ k : Fin K,
        (u k : ℝ) < (P.jacksonResolv *ᵥ fun j ↦
          (renewalCountNat (arrGap j) s ω : ℝ) - lam j * (s : ℝ)) k - (α k : ℝ) * (s : ℝ)} ≤
      ∑ k : Fin K, μ {ω | ∃ i : ℕ,
        (breve_v * hat_u) / ((K : ℝ) * hat_v * r) <
          ((i + 1 : ℕ) : ℝ) - (lam k + (α k : ℝ) / r) * (arrival (arrGap k) (i + 1) ω : ℝ)} := by
  intro S hat_u hat_v breve_v
  refine (measure_mono_ae ?_).trans (measure_iUnion_fintype_le _ _)
  filter_upwards [ae_all_iff.mpr hnonexp] with ω hne ⟨s, hs⟩
  obtain ⟨hthr_nn, k, hk⟩ := exists_coord_of_perron_lt hr hv_nn hS hv_eig hs
  have hcoeff_nn : 0 ≤ lam k + (α k : ℝ) / r :=
    add_nonneg (hlam k) (div_nonneg (α k).coe_nonneg hr.le)
  have hlin : (lam k + (α k : ℝ) / r) * (s : ℝ) = lam k * (s : ℝ) + (α k : ℝ) * (s : ℝ) / r := by
    ring
  have hn_pos : 0 < renewalCountNat (arrGap k) s ω := by
    by_contra h0; rw [show renewalCountNat (arrGap k) s ω = 0 by omega, Nat.cast_zero] at hk
    linarith [mul_nonneg hcoeff_nn s.coe_nonneg]
  refine Set.mem_iUnion.mpr ⟨k, renewalCountNat (arrGap k) s ω - 1, ?_⟩
  rw [Nat.sub_add_cancel hn_pos]
  linarith [mul_le_mul_of_nonneg_left
    (NNReal.coe_le_coe.mpr (arrival_renewalCountNat_le (hne k) s)) hcoeff_nn]

/-- Counterexample to the unscaled arrival maximal union bound: with $K = 2$,
$P = \begin{pmatrix} 0 & 1/2 \\ 0 & 1/2 \end{pmatrix}$ ($\hat{r} = 2$, $v = (1, 1)$), independent
equilibrium arrivals with $\xi_0 = \xi_1 = 1$, $\alpha = (1/10, 1/10)$, and $u = (1/2, 5/2)$, the
unscaled union bound vanishes while the simultaneous supremum event has probability $\ge 1/400$. -/
theorem counterexample_eq4 :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ k ↦ if k = 1 then (1 / 2 : ℝ) else 0
    let μ : Measure (ℝ × ℝ) := (Measure.dirac (1 : ℝ≥0)).equilibriumExcessLaw.prod
      (Measure.dirac (1 : ℝ≥0)).equilibriumExcessLaw
    let arrGap : Fin 2 → ℕ → ℝ × ℝ → ℝ≥0 := fun k i ω ↦
      if i = 0 then (if k = 0 then ω.1.toNNReal else ω.2.toNNReal) else 1
    let u : Fin 2 → ℝ≥0 := fun k ↦ if k = 0 then (1 / 2 : ℝ≥0) else (5 / 2 : ℝ≥0)
    P.IsSubstochasticRouting ∧
    P.jacksonResolvᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = (2 : ℝ) • (fun _ ↦ (1 : ℝ)) ∧
    (∑ k : Fin 2, μ {ω | ∃ i : ℕ, (5 / 4 : ℝ) <
      ((i + 1 : ℕ) : ℝ) - (1 + (1 / 10 : ℝ) / 2) * (arrival (arrGap k) (i + 1) ω : ℝ)}) <
    μ {ω | ∃ s : ℝ≥0, ∀ k : Fin 2, (u k : ℝ) <
      (P.jacksonResolv *ᵥ fun j ↦ (renewalCountNat (arrGap j) s ω : ℝ) - (s : ℝ)) k -
        (1 / 10 : ℝ) * (s : ℝ)} := by
  intro P μ arrGap u
  have _ := isProbabilityMeasure_dirac_eqExcess (a := (1 : ℝ≥0)) one_pos
  have ⟨hP_sub, hhatP⟩ := isSubstochastic_and_resolv_2x2 (P := P)
    (U := Matrix.of fun i j : Fin 2 ↦ if i = 0 then 1 else if j = 1 then 2 else 0)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [P])
    (fun i ↦ by fin_cases i <;> simp [P] <;> norm_num)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
      norm_num)
  refine ⟨hP_sub, by ext i; fin_cases i <;> simp [hhatP, Matrix.mulVec, dotProduct], ?_⟩
  have hrhs_zero : ∀ k : Fin 2, {ω : ℝ × ℝ | ∃ i : ℕ, (5 / 4 : ℝ) <
      ((i + 1 : ℕ) : ℝ) - (1 + (1 / 10 : ℝ) / 2) * (arrival (arrGap k) (i + 1) ω : ℝ)} = ∅ := by
    intro k; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro i; rw [arrival_delayed_const (T := arrGap k) (d := 1) rfl (fun _ ↦ rfl) i]; push_cast
    linarith [(arrGap k 0 ω).coe_nonneg, Nat.cast_nonneg (α := ℝ) i]
  simp only [hrhs_zero, measure_empty, Finset.sum_const_zero]
  have hpos : (0 : ℝ≥0∞) < μ (Set.Ioo (0 : ℝ) (1 / 20) ×ˢ Set.Ioo (0 : ℝ) (1 / 20)) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos
      (dirac_eqExcess_Ioo_pos (a := (1 : ℝ≥0)) (by norm_num) (by norm_num)).ne'
      (dirac_eqExcess_Ioo_pos (a := (1 : ℝ≥0)) (by norm_num) (by norm_num)).ne'
  refine hpos.trans_le (measure_mono fun ω ⟨h1, h2⟩ ↦ ⟨(1 / 20 : ℝ≥0), fun k ↦ ?_⟩)
  have hcnt0 := renewalCountNat_delayed_one_eq_one (T := arrGap 0) (fun _ ↦ rfl)
    (by simpa [arrGap, Real.coe_toNNReal _ h1.1.le] using h1.2)
  have hcnt1 := renewalCountNat_delayed_one_eq_one (T := arrGap 1) (fun _ ↦ rfl)
    (by simpa [arrGap, Real.coe_toNNReal _ h2.1.le] using h2.2)
  rw [hhatP]; match k with
  | 0 => simp only [u, ↓reduceIte, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.of_apply, one_mul, hcnt0]; norm_num
  | 1 => simp only [u, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, one_mul, hcnt0, hcnt1]; norm_num

/-- Sharp $1/K$ repaired routed-departure maximal union bound: dividing the Perron--Frobenius
threshold by the station count $K$ yields a valid union bound on the routed departure supremum
event for any nonexplosive service process with $B_l(s) \le s$. -/
theorem hatRoute_sup_bound_repaired {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Matrix (Fin K) (Fin K) ℝ} {r : ℝ} (hr : 0 < r) {v : Fin K → ℝ}
    (hv_nn : ∀ k, 0 ≤ v k) (hS : (Finset.univ.filter fun k : Fin K ↦ 0 < v k).Nonempty)
    (hv_eig : P.jacksonResolvᵀ *ᵥ v = r • v) (l : Fin K) {servGap : ℕ → Ω → ℝ≥0}
    {B : ℝ≥0 → Ω → ℝ≥0} (hB_le : ∀ s ω, B s ω ≤ s) {Phi : Fin K → ℕ → Ω → ℕ}
    (hPhi_zero : ∀ k ω, Phi k 0 ω = 0)
    (hnonexp : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ arrival servGap n ω) atTop atTop)
    (u α : Fin K → ℝ≥0) :
    let S := Finset.univ.filter fun k : Fin K ↦ 0 < v k
    let hat_u := S.sup' hS fun k ↦ (u k : ℝ)
    let hat_v := Finset.univ.sup' Finset.univ_nonempty v
    let breve_v := S.inf' hS v
    μ {ω | ∃ s : ℝ≥0, ∀ k : Fin K,
        (u k : ℝ) < (P.jacksonResolv *ᵥ fun j ↦
          P l j * (renewalCountNat servGap (B s ω) ω : ℝ) -
            (Phi j (renewalCountNat servGap (B s ω) ω) ω : ℝ)) k - (α k : ℝ) * (s : ℝ)} ≤
      ∑ k : Fin K, μ {ω | ∃ i : ℕ,
        (breve_v * hat_u) / ((K : ℝ) * hat_v * r) <
          P l k * ((i + 1 : ℕ) : ℝ) - (Phi k (i + 1) ω : ℝ) -
            (α k : ℝ) * (arrival servGap (i + 1) ω : ℝ) / r} := by
  intro S hat_u hat_v breve_v
  refine (measure_mono_ae ?_).trans (measure_iUnion_fintype_le _ _)
  filter_upwards [hnonexp] with ω hne ⟨s, hs⟩
  have hsB : ∀ k : Fin K, (u k : ℝ) < (P.jacksonResolv *ᵥ fun j ↦
      P l j * (renewalCountNat servGap (B s ω) ω : ℝ) -
        (Phi j (renewalCountNat servGap (B s ω) ω) ω : ℝ)) k - (α k : ℝ) * (B s ω : ℝ) :=
    fun k ↦ by
      linarith [hs k, mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hB_le s ω))
        (α k).coe_nonneg]
  obtain ⟨hthr_nn, k, hk⟩ := exists_coord_of_perron_lt hr hv_nn hS hv_eig hsB
  have hn_pos : 0 < renewalCountNat servGap (B s ω) ω := by
    by_contra h0
    rw [show renewalCountNat servGap (B s ω) ω = 0 by omega, hPhi_zero, Nat.cast_zero, mul_zero,
      sub_zero] at hk
    linarith [div_nonneg (mul_nonneg (α k).coe_nonneg (B s ω).coe_nonneg) hr.le]
  refine Set.mem_iUnion.mpr ⟨k, renewalCountNat servGap (B s ω) ω - 1, ?_⟩
  rw [Nat.sub_add_cancel hn_pos]
  linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (NNReal.coe_le_coe.mpr (arrival_renewalCountNat_le hne (B s ω))) (α k).coe_nonneg) hr.le]

/-- Counterexample to the unscaled routed-departure union bound after the $B_l(s) \le s$
relaxation (`B_0(s) = s`): with $K = 2$,
$P = \begin{pmatrix} 1/4 & 1/4 \\ 0 & 1/2 \end{pmatrix}$ ($\hat{r} = 2$, $v = (1, 1)$), $l = 0$,
equilibrium service renewal process ($\eta_0 = 1$), independent i.i.d. routing
$(\frac12, \frac14, \frac14)$, $B_0(s) = s$, $\alpha = (1/2, 1/2)$, and $u = (3/10, 3/5)$, the
unscaled union bound vanishes while the simultaneous supremum over $S_0(s)$ has probability
$\ge 1/40$. -/
theorem counterexample_eq10 :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun l k ↦
      if l = 0 then (1 / 4 : ℝ) else if k = 1 then (1 / 2 : ℝ) else 0
    let ρ : Measure (Fin 3) := ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 +
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1 + ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 2
    let μ : Measure (ℝ × (ℕ → Fin 3)) :=
      (Measure.dirac (1 : ℝ≥0)).equilibriumExcessLaw.prod (Measure.infinitePi fun _ : ℕ ↦ ρ)
    let servGap : ℕ → ℝ × (ℕ → Fin 3) → ℝ≥0 := fun i ω ↦ if i = 0 then ω.1.toNNReal else 1
    let Phi : Fin 2 → ℕ → ℝ × (ℕ → Fin 3) → ℕ := fun k m ω ↦
      ∑ i ∈ Finset.range m, if ω.2 i = k.succ then 1 else 0
    let u : Fin 2 → ℝ≥0 := fun k ↦ if k = 0 then (3 / 10 : ℝ≥0) else (3 / 5 : ℝ≥0)
    P.IsSubstochasticRouting ∧
    P.jacksonResolvᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = (2 : ℝ) • (fun _ ↦ (1 : ℝ)) ∧
    (∑ k : Fin 2, μ {ω | ∃ i : ℕ, (3 / 10 : ℝ) <
      P 0 k * ((i + 1 : ℕ) : ℝ) - (Phi k (i + 1) ω : ℝ) -
        (1 / 2 : ℝ) * (arrival servGap (i + 1) ω : ℝ) / 2}) <
    μ {ω | ∃ s : ℝ≥0, ∀ k : Fin 2, (u k : ℝ) <
      (P.jacksonResolv *ᵥ fun j ↦
        P 0 j * (renewalCountNat servGap s ω : ℝ) -
          (Phi j (renewalCountNat servGap s ω) ω : ℝ)) k - (1 / 2 : ℝ) * (s : ℝ)} := by
  intro P ρ μ servGap Phi u
  have _ := isProbabilityMeasure_dirac_eqExcess (a := (1 : ℝ≥0)) one_pos
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]; norm_cast; norm_num⟩
  have ⟨hP_sub, hhatP⟩ := isSubstochastic_and_resolv_2x2 (P := P)
    (U := Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 4 / 3 else 2 / 3) else if j = 1 then 2 else 0)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [P])
    (fun i ↦ by fin_cases i <;> simp [P] <;> norm_num)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> norm_num)
  refine ⟨hP_sub, by ext i; fin_cases i <;>
    simp [hhatP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num, ?_⟩
  have hrhs_zero : ∀ k : Fin 2, {ω : ℝ × (ℕ → Fin 3) | ∃ i : ℕ, (3 / 10 : ℝ) <
      P 0 k * ((i + 1 : ℕ) : ℝ) - (Phi k (i + 1) ω : ℝ) -
        (1 / 2 : ℝ) * (arrival servGap (i + 1) ω : ℝ) / 2} = ∅ := by
    intro k; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro i; rw [arrival_delayed_const (T := servGap) (d := 1) rfl (fun _ ↦ rfl) i]; push_cast
    rw [show P 0 k = 1 / 4 by fin_cases k <;> simp [P]]
    linarith [(servGap 0 ω).coe_nonneg, Nat.cast_nonneg (α := ℝ) (Phi k (i + 1) ω)]
  simp only [hrhs_zero, measure_empty, Finset.sum_const_zero]
  have hpi : (Measure.infinitePi fun _ : ℕ ↦ ρ) {f : ℕ → Fin 3 | f 0 = 0} =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [show ({f : ℕ → Fin 3 | f 0 = 0} : Set (ℕ → Fin 3)) =
        Set.pi ({0} : Finset ℕ) (fun _ ↦ {0}) by ext; simp,
      Measure.infinitePi_pi (fun _ : ℕ ↦ ρ) (fun _ _ ↦ measurableSet_singleton 0),
      Finset.prod_singleton]; simp [ρ]
  have hpos : (0 : ℝ≥0∞) < μ (Set.Ioo (0 : ℝ) (1 / 20) ×ˢ {f : ℕ → Fin 3 | f 0 = 0}) := by
    rw [Measure.prod_prod, hpi]
    exact ENNReal.mul_pos
      (dirac_eqExcess_Ioo_pos (a := (1 : ℝ≥0)) (by norm_num) (by norm_num)).ne' (by norm_num)
  refine hpos.trans_le (measure_mono fun ω ⟨h1, hf0⟩ ↦ ⟨(1 / 20 : ℝ≥0), fun k ↦ ?_⟩)
  have hcnt := renewalCountNat_delayed_one_eq_one (T := servGap) (fun _ ↦ rfl)
    (by simpa [servGap, Real.coe_toNNReal _ h1.1.le] using h1.2)
  have hPhi0 : ∀ j : Fin 2, Phi j 1 ω = 0 := fun j ↦ by
    simp only [Phi, Finset.range_one, Finset.sum_singleton, Set.mem_ofPred_eq.mp hf0]
    fin_cases j <;> decide
  rw [hhatP, hcnt]; fin_cases k <;>
    simp [u, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hPhi0] <;> norm_num

/-- Centered-departure supremum bound: for any station count $K \ge 1$, thresholds
$u, \alpha \in \mathbb{R}_+^K$, service rates $\mu \in \mathbb{R}^K$, busy times
$B_k(s) \le s$, and almost surely nonexplosive service renewal processes $S_k$, the coordinatewise
centered-departure supremum probability is bounded by the minimum over $k$ of the jump-time
supremum probabilities. -/
theorem centeredDep_sup_bound_eq11 {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {servGap : Fin K → ℕ → Ω → ℝ≥0} {B : Fin K → ℝ≥0 → Ω → ℝ≥0}
    (hB_le : ∀ k s ω, B k s ω ≤ s) (mu : Fin K → ℝ)
    (hnonexp : ∀ k, ∀ᵐ ω ∂μ, Tendsto (fun n ↦ arrival (servGap k) n ω) atTop atTop)
    (u α : Fin K → ℝ≥0) :
    μ {ω | ∀ k : Fin K, ∃ s : ℝ≥0,
        (u k : ℝ) < mu k * (B k s ω : ℝ) - (renewalCountNat (servGap k) (B k s ω) ω : ℝ) -
          (α k : ℝ) * (s : ℝ)} ≤
      Finset.univ.inf' Finset.univ_nonempty fun k : Fin K ↦
        μ {ω | ∃ i : ℕ, (u k : ℝ) < -((i + 1 : ℕ) : ℝ) + 1 +
          (mu k - (α k : ℝ)) * (arrival (servGap k) (i + 1) ω : ℝ)} := by
  refine Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ measure_mono_ae ?_
  filter_upwards [hnonexp k] with ω hne hω
  obtain ⟨s, hs⟩ := hω k; set n := renewalCountNat (servGap k) (B k s ω) ω
  have h1 : (u k : ℝ) < (mu k - (α k : ℝ)) * (B k s ω : ℝ) - (n : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hB_le k s ω)) (α k).coe_nonneg]
  have hdiff_pos : 0 < mu k - (α k : ℝ) := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle (B k s ω).coe_nonneg,
      (u k).coe_nonneg, Nat.cast_nonneg (α := ℝ) n]
  refine ⟨n, ?_⟩
  have hmul := mul_lt_mul_of_pos_left
    (NNReal.coe_lt_coe.mpr (lt_arrival_renewalCountNat_succ hne (B k s ω))) hdiff_pos
  push_cast; linarith

end HatBoundErrata

end Papers.arxiv_2511_00873
