module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "New $q$-identities
   Via $q$-Derivative of Basic Hypergeometric Series with Respect to Parameters",
   arXiv:2502.20109, https://arxiv.org/abs/2502.20109. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20109.Operators
public import Papers.arxiv_2502_20109.QDiffIdentities
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# $q$-Identities from the $q$-Gauss Sum and Jackson's Transformation

This module formalizes Sections 5.1 and 5.3 of `arXiv:2502.20109` under standard Lean axioms:

* Repaired **Theorem 13** (`qDiffOp_iterate_phi21_qGauss`): iterated $q$-differentiation of the
  $q$-Gauss sum ${}_2\phi_1(a, b; c; q, c / (ab)) = (c/a, c/b; q)_\infty / (c, c/(ab); q)_\infty$
  with respect to $c$.
* **Jackson's transformation** (`jackson_phi21_eq_phi22`): the ${}_2\phi_1 \to {}_2\phi_2$
  transformation formula proved via absolute convergence and double-sum rearrangement.
* Repaired **Theorem 16** (`qDiffOp_iterate_jackson_eq` and `phi32_eq_jackson_qDiffOp`):
  iterated $q$-differentiation of Jackson's transformation with respect to $c$.
-/

public section

namespace Papers.arxiv_2502_20109

/-! ### Private algebraic and analytic helpers -/

section Helpers

private lemma qPochhammer_pow_shift_mul {K : Type*} [CommRing K] (q : K) {i k : ℕ}
    (hik : i ≤ k) (m : ℕ) :
    TauCeti.qPochhammer (q ^ i) q m * TauCeti.qPochhammer (q ^ (m + i)) q (k - i) =
      TauCeti.qPochhammer (q ^ i) q (k - i) * TauCeti.qPochhammer (q ^ k) q m := by
  rw [show q ^ (m + i) = q ^ i * q ^ m by rw [pow_add, mul_comm],
    ← TauCeti.qPochhammer_add (q ^ i) q m (k - i), add_comm m (k - i),
    TauCeti.qPochhammer_add (q ^ i) q (k - i) m, ← pow_add, Nat.add_sub_cancel' hik]

private lemma qPochhammer_pow_succ_shift {K : Type*} [CommRing K] (q : K) (p k : ℕ) :
    TauCeti.qPochhammer q q p * TauCeti.qPochhammer (q ^ (p + 1)) q k =
      TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ (k + 1)) q p := by
  rw [show q ^ (p + 1) = q * q ^ p by rw [pow_succ'],
    ← TauCeti.qPochhammer_add q q p k, add_comm p k,
    TauCeti.qPochhammer_add q q k p, ← pow_succ']

private lemma qPochhammer_self_mul_prod_sub' {K : Type*} [CommRing K] (q : K) {n i : ℕ}
    (hin : i ≤ n) :
    TauCeti.qPochhammer q q (n - i) * (∏ j ∈ Finset.range i, (1 - q ^ (n - j))) =
      TauCeti.qPochhammer q q n := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hin' : i ≤ n := Nat.le_of_succ_le hin
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    have hstep : TauCeti.qPochhammer q q (n - (i + 1)) * (1 - q ^ (n - i)) =
        TauCeti.qPochhammer q q (n - i) := by
      conv_rhs => rw [hsub, TauCeti.qPochhammer_succ]
      rw [← pow_succ' q (n - (i + 1)), ← hsub]
    calc
      TauCeti.qPochhammer q q (n - (i + 1)) * ∏ j ∈ Finset.range (i + 1), (1 - q ^ (n - j))
          = (TauCeti.qPochhammer q q (n - (i + 1)) * (1 - q ^ (n - i))) *
              ∏ j ∈ Finset.range i, (1 - q ^ (n - j)) := by
            rw [Finset.prod_range_succ]; ring
      _ = TauCeti.qPochhammer q q n := by rw [hstep, ih hin']

private lemma qPochhammer_pow_mul_ne_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {i : ℕ} (hi : 1 ≤ i) (m : ℕ) : q ^ i * q ^ m ≠ 1 := by
  intro h1
  have hlt : ‖q ^ i * q ^ m‖ < 1 := by
    rw [← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma qPochhammer_self_pow_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {i : ℕ} (hi : 1 ≤ i) (m : ℕ) :
    TauCeti.qPochhammer (q ^ i) q m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  exact fun r _ ↦ qPochhammer_pow_mul_ne_one hq hi r

private lemma qPochhammer_ne_zero_of_forall {K : Type*} [CommRing K] [IsDomain K]
    {c q : K} (hc : ∀ m : ℕ, c * q ^ m ≠ 1) (n : ℕ) : TauCeti.qPochhammer c q n ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun m _ ↦ hc m

private lemma sum_range_succ_eq_zero_add_Icc {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range (k + 1), f i) = f 0 + ∑ i ∈ Finset.Icc 1 k, f i := by
  have hIco : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by ext x; simp
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 1), hIco]

private lemma tsum_ite_le_eq_tsum_add {𝕜 : Type*} [NormedField 𝕜]
    (i : ℕ) (f : ℕ → 𝕜) (hf : Summable fun m ↦ f (m + i)) :
    Summable (fun n ↦ if i ≤ n then f n else 0) ∧
      (∑' n : ℕ, (if i ≤ n then f n else 0)) = ∑' m : ℕ, f (m + i) := by
  let g : ℕ → 𝕜 := fun n ↦ if i ≤ n then f n else 0
  have hg_shift : (fun m ↦ g (m + i)) = fun m ↦ f (m + i) := by
    ext m; simp [g]
  have hg : Summable g := (summable_nat_add_iff i).mp (hg_shift ▸ hf)
  refine ⟨hg, ?_⟩
  rw [← hg.sum_add_tsum_nat_add i, Finset.sum_eq_zero, zero_add]
  · exact tsum_congr fun m ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left i m) h
  · intro n hn
    exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hn) (not_lt.mpr h)

private lemma tsum_prod_eq_tsum_sum_range {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (F : ℕ → ℕ → 𝕜) (hF : Summable (Function.uncurry F)) :
    (∑' n : ℕ, ∑' m : ℕ, F n m) = ∑' k : ℕ, ∑ n ∈ Finset.range (k + 1), F n (k - n) := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hF_sigma : Summable fun x : Σ k : ℕ, Finset.antidiagonal k ↦
      F (e x).1 (e x).2 := e.summable_iff.mpr hF
  have he : (∑' p : ℕ × ℕ, Function.uncurry F p) =
      ∑' n : ℕ, ∑' m : ℕ, F n m := hF.tsum_prod
  rw [← he, ← e.tsum_eq (Function.uncurry F)]
  dsimp only [Function.uncurry]
  rw [hF_sigma.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  refine tsum_congr fun k ↦ ?_
  rw [tsum_fintype]
  change (∑ x : Finset.antidiagonal k, (fun p : ℕ × ℕ ↦ F p.1 p.2) (x : ℕ × ℕ)) = _
  rw [Finset.sum_coe_sort (Finset.antidiagonal k) (fun p : ℕ × ℕ ↦ F p.1 p.2),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ F k]

private lemma exists_pos_le_norm_qPochhammer {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {d q : 𝕜} (hq : ‖q‖ < 1) (hd : ∀ k : ℕ, d * q ^ k ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ ‖TauCeti.qPochhammer d q n‖ := by
  set L := TauCeti.qPochhammerInf d q
  have hL_ne : L ≠ 0 := TauCeti.qPochhammerInf_ne_zero hq hd
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL_ne
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (TauCeti.tendsto_qPochhammer hq d)
    (‖L‖ / 2) (half_pos hL_pos)
  have hfin : ∀ M : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ n < M, δ ≤ ‖TauCeti.qPochhammer d q n‖ := by
    intro M
    induction M with
    | zero => exact ⟨1, one_pos, fun n hn ↦ absurd hn (Nat.not_lt_zero n)⟩
    | succ M ih =>
      obtain ⟨δ, hδ_pos, hδ⟩ := ih
      have hM_ne : TauCeti.qPochhammer d q M ≠ 0 := qPochhammer_ne_zero_of_forall hd M
      have hM_pos : 0 < ‖TauCeti.qPochhammer d q M‖ := norm_pos_iff.mpr hM_ne
      refine ⟨min δ ‖TauCeti.qPochhammer d q M‖, lt_min hδ_pos hM_pos, fun n hn ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hnM | rfl
      · exact (min_le_left _ _).trans (hδ n hnM)
      · exact min_le_right _ _
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hfin N
  refine ⟨min δ₀ (‖L‖ / 2), lt_min hδ₀_pos (half_pos hL_pos), fun n ↦ ?_⟩
  rcases lt_or_ge n N with hnN | hNn
  · exact (min_le_left _ _).trans (hδ₀ n hnN)
  · have hdist : ‖TauCeti.qPochhammer d q n - L‖ < ‖L‖ / 2 := by
      simpa [dist_eq_norm] using hN n hNn
    have htri : ‖L‖ - ‖TauCeti.qPochhammer d q n‖ ≤ ‖TauCeti.qPochhammer d q n - L‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le L (TauCeti.qPochhammer d q n)
    exact (min_le_right _ _).trans (by linarith)

private lemma summable_norm_pow_choose_two_mul_pow' {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    Summable fun k : ℕ ↦ ‖q‖ ^ (k.choose 2) * ‖w‖ ^ k := by
  have hs := (QCalculus.summable_norm_euler_qPochhammerInf hq w).mul_left
    (Real.exp (‖q‖ / (1 - ‖q‖)))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hs
  have hne : ‖TauCeti.qPochhammer q q k‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k)
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hle := mul_le_mul_of_nonneg_right (QCalculus.norm_qPochhammer_le_exp q hq k)
    (div_nonneg (by positivity : 0 ≤ ‖q‖ ^ k.choose 2 * ‖w‖ ^ k)
      (norm_nonneg (TauCeti.qPochhammer q q k)))
  rwa [mul_div_cancel₀ _ hne] at hle

private lemma qDiffOp_iterate_qPochhammer_mul_prod {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a q : 𝕜) (n k : ℕ) (x : 𝕜) :
    (qDiffOp q)^[k] (fun t ↦ TauCeti.qPochhammer (a * t) q n) x =
      (-a) ^ k * q ^ (k.choose 2) * (∏ j ∈ Finset.range k, (1 - q ^ (n - j))) *
        TauCeti.qPochhammer (a * q ^ k * x) q (n - k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      show (qDiffOp q)^[k] (fun t ↦ TauCeti.qPochhammer (a * t) q n) =
        fun t ↦ (-a) ^ k * q ^ (k.choose 2) *
          (∏ j ∈ Finset.range k, (1 - q ^ (n - j))) *
          TauCeti.qPochhammer (a * q ^ k * t) q (n - k) from funext ih,
      qDiffOp_const_mul]
    by_cases hnk : n ≤ k
    · have hmem : n ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      rw [Nat.sub_eq_zero_of_le hnk,
        show (fun t ↦ TauCeti.qPochhammer (a * q ^ k * t) q 0) = fun _ ↦ 1 from
          funext fun _ ↦ TauCeti.qPochhammer_zero _ _,
        qDiffOp_const, mul_zero, Finset.prod_eq_zero hmem (by simp), mul_zero, zero_mul]
    · have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
      have hch : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
      rw [hsub1, qDiffOp_qPochhammer_succ (a * q ^ k) q (n - (k + 1)) x,
        Finset.prod_range_succ, ← hsub1, hch, pow_add q (k.choose 2) k, pow_succ (-a) k,
        pow_succ q k, show a * q ^ k * q * x = a * (q ^ k * q) * x by ring]
      ring

private lemma qDiffOp_iterate_qPochhammer_div_min' {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a b q : 𝕜) (n k : ℕ) {x : 𝕜} (hx : x ≠ 0) (hq : q ≠ 0)
    (hqn : TauCeti.qPochhammer q q n ≠ 0)
    (hbx : TauCeti.qPochhammer (b * x) q (n + k) ≠ 0) :
    (qDiffOp q)^[k] (fun t ↦ TauCeti.qPochhammer (a * t) q n /
        TauCeti.qPochhammer (b * t) q n) x =
      (TauCeti.qPochhammer q q n / TauCeti.qPochhammer (b * x) q (n + k)) *
        ∑ i ∈ Finset.range (min k n + 1),
          QAnalogue.qBinom q k i * q ^ (i.choose 2) * (-a) ^ i * b ^ (k - i) *
            TauCeti.qPochhammer (a * q ^ i * x) q (n - i) *
            (TauCeti.qPochhammer (b * x) q i * TauCeti.qPochhammer (q ^ n) q (k - i) /
              TauCeti.qPochhammer q q (n - i)) := by
  rw [show (fun t ↦ TauCeti.qPochhammer (a * t) q n / TauCeti.qPochhammer (b * t) q n) =
      fun t ↦ TauCeti.qPochhammer (a * t) q n * (TauCeti.qPochhammer (b * t) q n)⁻¹ from
        funext fun _ ↦ div_eq_mul_inv _ _,
    qDiffOp_iterate_mul q (fun t ↦ TauCeti.qPochhammer (a * t) q n)
      (fun t ↦ (TauCeti.qPochhammer (b * t) q n)⁻¹) k hx hq]
  have htrunc :
      (∑ i ∈ Finset.range (k + 1),
          QAnalogue.qBinom q k i * (qDiffOp q)^[i] (fun t ↦ TauCeti.qPochhammer (a * t) q n) x *
            (qDiffOp q)^[k - i] (fun t ↦ (TauCeti.qPochhammer (b * t) q n)⁻¹) (q ^ i * x)) =
        ∑ i ∈ Finset.range (min k n + 1),
          QAnalogue.qBinom q k i * (qDiffOp q)^[i] (fun t ↦ TauCeti.qPochhammer (a * t) q n) x *
            (qDiffOp q)^[k - i] (fun t ↦ (TauCeti.qPochhammer (b * t) q n)⁻¹) (q ^ i * x) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi1 hi2 ↦ ?_
    rw [Finset.mem_range] at hi1 hi2
    rw [qDiffOp_iterate_qPochhammer_of_lt a q (by omega) x, mul_zero, zero_mul]
  rw [htrunc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hin : i ≤ n := by omega
  have hqni : TauCeti.qPochhammer q q (n - i) ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.sub_le n i) hqn
  have hbxi : TauCeti.qPochhammer (b * x) q i ≠ 0 := qPochhammer_ne_zero_of_le (by omega) hbx
  have hbxqi : TauCeti.qPochhammer (b * (q ^ i * x)) q ((k - i) + n) ≠ 0 := by
    have hadd := TauCeti.qPochhammer_add (b * x) q i ((k - i) + n)
    rw [show i + (k - i + n) = n + k by omega] at hadd
    rw [hadd] at hbx
    simpa only [show b * x * q ^ i = b * (q ^ i * x) by ring] using right_ne_zero_of_mul hbx
  have hprod_eq : ∏ j ∈ Finset.range i, (1 - q ^ (n - j)) =
      TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - i) :=
    eq_div_of_mul_eq hqni (by rw [mul_comm]; exact qPochhammer_self_mul_prod_sub' q hin)
  have hden : TauCeti.qPochhammer (b * x) q i *
      TauCeti.qPochhammer (b * (q ^ i * x)) q ((k - i) + n) =
      TauCeti.qPochhammer (b * x) q (n + k) := by
    have hadd := TauCeti.qPochhammer_add (b * x) q i ((k - i) + n)
    rw [show i + (k - i + n) = n + k by omega,
      show b * x * q ^ i = b * (q ^ i * x) by ring] at hadd
    exact hadd.symm
  have hinv_eq : (TauCeti.qPochhammer (b * (q ^ i * x)) q ((k - i) + n))⁻¹ =
      TauCeti.qPochhammer (b * x) q i / TauCeti.qPochhammer (b * x) q (n + k) := by
    rw [← hden, ← div_div, div_self hbxi, one_div]
  rw [qDiffOp_iterate_qPochhammer_mul_prod a q n i x, hprod_eq,
    qDiffOp_iterate_qPochhammer_inv b q (k - i) n hbxqi,
    div_eq_mul_inv (TauCeti.qPochhammer (q ^ n) q (k - i) * b ^ (k - i)), hinv_eq]
  field_simp [hqni, hbx]

end Helpers

/-! ### Section 5.1: Repaired Theorem 13 ($q$-Gauss Differentiation) -/

section QGaussDiff

private lemma qGauss_diff_term_i0_alg {𝕜 : Type*} [Field 𝕜]
    {da db dq dck Pa Pb Pqk Pqk1 Pqp Pq2 Pck Pck1 Pcp1 Pqpc cp ab abp c : 𝕜}
    (hab : ab ≠ 0) (habp : abp ≠ 0) (hqp : Pqp ≠ 0) (hq2 : Pq2 ≠ 0) (hck : Pck ≠ 0)
    (hdck : dck ≠ 0) (hck1 : Pck1 ≠ 0) (hdq : dq ≠ 0) (hqpc : Pqpc ≠ 0)
    (hmerge : Pcp1 * Pqpc = Pck * dck * Pck1) :
    da * Pa * (db * Pb) / Pcp1 * (abp⁻¹ * ab⁻¹) * (Pqk * Pqk1 / Pqp / (dq * Pq2 * Pqpc)) *
        (cp * c) =
      da * db * Pqk * (c / ab) / (Pck * dq * dck) *
        (Pa * Pb * Pqk1 / (Pqp * (Pck1 * Pq2)) * (cp / abp)) := by
  have hcp1 : Pcp1 = Pck * dck * Pck1 / Pqpc := eq_div_of_mul_eq hqpc hmerge
  rw [hcp1]
  field_simp [hab, habp, hqp, hq2, hck, hdck, hck1, hdq, hqpc]

private lemma qGauss_diff_term_i0 {𝕜 : Type*} [NormedField 𝕜] {a b c q : 𝕜} {k : ℕ}
    (hq1 : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : ∀ m : ℕ, c * q ^ m ≠ 1) (p : ℕ) :
    QAnalogue.qBinom q k 0 *
        (TauCeti.qPochhammer a q (p + 1) * TauCeti.qPochhammer b q (p + 1) /
          TauCeti.qPochhammer c q (p + 1)) *
        (a * b)⁻¹ ^ (p + 1) *
        (TauCeti.qPochhammer (q ^ (p + 1)) q (k - 0) * TauCeti.qPochhammer c q 0 *
          (1 : 𝕜) ^ (k - 0) /
          (TauCeti.qPochhammer q q (p + 1 - 0) *
            TauCeti.qPochhammer (1 * q ^ (p + 1) * c) q k)) *
        c ^ (p + 1 - 0) =
      ((1 - a) * (1 - b) * TauCeti.qPochhammer q q k * (c / (a * b)) /
          (TauCeti.qPochhammer c q k * (1 - q) * (1 - c * q ^ k))) *
        QCalculus.basicHypergeomTerm ![a * q, b * q, q ^ (k + 1)]
          ![c * q ^ (k + 1), q ^ 2] q (c / (a * b)) p := by
  have hqp : TauCeti.qPochhammer q q p ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 p
  have hq2p : TauCeti.qPochhammer (q ^ 2) q p ≠ 0 :=
    qPochhammer_self_pow_ne_zero hq1 (by omega) p
  have hck : TauCeti.qPochhammer c q k ≠ 0 := qPochhammer_ne_zero_of_forall hc k
  have h1ck : 1 - c * q ^ k ≠ 0 := sub_ne_zero.mpr (hc k).symm
  have hck1p : TauCeti.qPochhammer (c * q ^ (k + 1)) q p ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro m _; rw [mul_assoc, ← pow_add]; exact hc (k + 1 + m)
  have hqpc_ne : TauCeti.qPochhammer (q ^ (p + 1) * c) q k ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro m _; rw [show q ^ (p + 1) * c * q ^ m = c * q ^ (p + 1 + m) by ring]; exact hc _
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq1
  have hqshift : TauCeti.qPochhammer (q ^ (p + 1)) q k =
      TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ (k + 1)) q p /
        TauCeti.qPochhammer q q p :=
    eq_div_of_mul_eq hqp (by rw [mul_comm]; exact qPochhammer_pow_succ_shift q p k)
  have hc_merge : TauCeti.qPochhammer c q (p + 1) *
      TauCeti.qPochhammer (q ^ (p + 1) * c) q k =
      TauCeti.qPochhammer c q k * (1 - c * q ^ k) *
        TauCeti.qPochhammer (c * q ^ (k + 1)) q p := by
    rw [show q ^ (p + 1) * c = c * q ^ (p + 1) by ring, ← TauCeti.qPochhammer_add,
      add_comm (p + 1) k, TauCeti.qPochhammer_add,
      TauCeti.qPochhammer_succ_left (c * q ^ k) q p, mul_assoc c (q ^ k) q, ← pow_succ]
    ring
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_three, Fin.prod_univ_two,
    show ((1 : ℤ) + (2 : ℕ) - (3 : ℕ)) = 0 from rfl, zpow_zero, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_zero,
    Nat.sub_zero, one_pow, mul_one, one_mul]
  rw [TauCeti.qPochhammer_succ_left a q p, TauCeti.qPochhammer_succ_left b q p,
    TauCeti.qPochhammer_succ_left q q p, ← sq, hqshift, pow_succ (a * b)⁻¹ p, pow_succ c p,
    div_pow, inv_pow]
  exact qGauss_diff_term_i0_alg (mul_ne_zero ha hb) (pow_ne_zero p (mul_ne_zero ha hb))
    hqp hq2p hck h1ck hck1p h1q hqpc_ne hc_merge

private lemma qGauss_diff_term_succ {𝕜 : Type*} [NormedField 𝕜] {a b c q : 𝕜} {k i : ℕ}
    (hi : 1 ≤ i) (hik : i ≤ k) (hq1 : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : ∀ m : ℕ, c * q ^ m ≠ 1) (m : ℕ) :
    QAnalogue.qBinom q k i *
        (TauCeti.qPochhammer a q (m + i) * TauCeti.qPochhammer b q (m + i) /
          TauCeti.qPochhammer c q (m + i)) *
        (a * b)⁻¹ ^ (m + i) *
        (TauCeti.qPochhammer (q ^ (m + i)) q (k - i) * TauCeti.qPochhammer c q i *
          (1 : 𝕜) ^ (k - i) /
          (TauCeti.qPochhammer q q (m + i - i) *
            TauCeti.qPochhammer (1 * q ^ (m + i) * c) q k)) *
        c ^ (m + i - i) =
      (QAnalogue.qBinom q k i *
          (TauCeti.qPochhammer c q i * TauCeti.qPochhammer a q i *
            TauCeti.qPochhammer b q i * TauCeti.qPochhammer (q ^ i) q (k - i) /
            (TauCeti.qPochhammer c q k * TauCeti.qPochhammer (c * q ^ k) q i)) *
          (a * b)⁻¹ ^ i) *
        QCalculus.basicHypergeomTerm ![a * q ^ i, b * q ^ i, q ^ k]
          ![c * q ^ (k + i), q ^ i] q (c / (a * b)) m := by
  have hqm : TauCeti.qPochhammer q q m ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 m
  have hqim : TauCeti.qPochhammer (q ^ i) q m ≠ 0 := qPochhammer_self_pow_ne_zero hq1 hi m
  have hck : TauCeti.qPochhammer c q k ≠ 0 := qPochhammer_ne_zero_of_forall hc k
  have hcki : TauCeti.qPochhammer (c * q ^ k) q i ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro r _; rw [mul_assoc, ← pow_add]; exact hc (k + r)
  have hckim : TauCeti.qPochhammer (c * q ^ (k + i)) q m ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro r _; rw [mul_assoc, ← pow_add]; exact hc (k + i + r)
  have hq_shift : TauCeti.qPochhammer (q ^ (m + i)) q (k - i) =
      TauCeti.qPochhammer (q ^ i) q (k - i) * TauCeti.qPochhammer (q ^ k) q m /
        TauCeti.qPochhammer (q ^ i) q m :=
    eq_div_of_mul_eq hqim (by rw [mul_comm]; exact qPochhammer_pow_shift_mul q hik m)
  have hc_merge : TauCeti.qPochhammer c q (m + i) *
      TauCeti.qPochhammer (1 * q ^ (m + i) * c) q k =
      TauCeti.qPochhammer c q k * TauCeti.qPochhammer (c * q ^ k) q i *
        TauCeti.qPochhammer (c * q ^ (k + i)) q m := by
    rw [show 1 * q ^ (m + i) * c = c * q ^ (m + i) by ring, ← TauCeti.qPochhammer_add,
      add_comm (m + i) k, show k + (m + i) = (k + i) + m by omega,
      TauCeti.qPochhammer_add, TauCeti.qPochhammer_add c q k i, mul_assoc]
  have hc_inv : (TauCeti.qPochhammer c q (m + i))⁻¹ *
      (TauCeti.qPochhammer (1 * q ^ (m + i) * c) q k)⁻¹ =
      (TauCeti.qPochhammer c q k * TauCeti.qPochhammer (c * q ^ k) q i *
        TauCeti.qPochhammer (c * q ^ (k + i)) q m)⁻¹ := by
    rw [← mul_inv, hc_merge]
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_three, Fin.prod_univ_two,
    show ((1 : ℤ) + (2 : ℕ) - (3 : ℕ)) = 0 from rfl, zpow_zero, mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Nat.add_sub_cancel, one_pow, mul_one]
  rw [add_comm m i, TauCeti.qPochhammer_add a q i m, TauCeti.qPochhammer_add b q i m,
    add_comm i m, hq_shift, pow_add (a * b)⁻¹ m i, div_pow]
  calc QAnalogue.qBinom q k i *
        (TauCeti.qPochhammer a q i * TauCeti.qPochhammer (a * q ^ i) q m *
            (TauCeti.qPochhammer b q i * TauCeti.qPochhammer (b * q ^ i) q m) /
          TauCeti.qPochhammer c q (m + i)) *
        ((a * b)⁻¹ ^ m * (a * b)⁻¹ ^ i) *
        (TauCeti.qPochhammer (q ^ i) q (k - i) * TauCeti.qPochhammer (q ^ k) q m /
            TauCeti.qPochhammer (q ^ i) q m * TauCeti.qPochhammer c q i /
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (1 * q ^ (m + i) * c) q k)) *
        c ^ m
      = (TauCeti.qPochhammer c q (m + i))⁻¹ *
          (TauCeti.qPochhammer (1 * q ^ (m + i) * c) q k)⁻¹ *
          (QAnalogue.qBinom q k i *
            (TauCeti.qPochhammer a q i * TauCeti.qPochhammer (a * q ^ i) q m *
              (TauCeti.qPochhammer b q i * TauCeti.qPochhammer (b * q ^ i) q m)) *
            ((a * b)⁻¹ ^ m * (a * b)⁻¹ ^ i) *
            (TauCeti.qPochhammer (q ^ i) q (k - i) * TauCeti.qPochhammer (q ^ k) q m /
              TauCeti.qPochhammer (q ^ i) q m * TauCeti.qPochhammer c q i /
              TauCeti.qPochhammer q q m) * c ^ m) := by ring
    _ = (TauCeti.qPochhammer c q k * TauCeti.qPochhammer (c * q ^ k) q i *
          TauCeti.qPochhammer (c * q ^ (k + i)) q m)⁻¹ * _ := by rw [hc_inv]
    _ = _ := by
      rw [inv_pow]
      field_simp [ha, hb, hqm, hqim, hck, hcki, hckim]

/-- **Repaired Theorem 13** (`main.tex:566-611`): iterated $q$-differentiation of the $q$-Gauss
sum with respect to $c$. -/
theorem qDiffOp_iterate_phi21_qGauss {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {a b c q : 𝕜} {k : ℕ} (hk : 1 ≤ k) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hc0 : c ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hcab : ‖c / (a * b)‖ < 1)
    (hc : ∀ m : ℕ, c * q ^ m ≠ 1) (hca : TauCeti.qPochhammer (c / a) q k ≠ 0)
    (hcb : TauCeti.qPochhammer (c / b) q k ≠ 0) :
    ((1 - a) * (1 - b) * TauCeti.qPochhammer q q k * (c / (a * b)) /
        (TauCeti.qPochhammer c q k * (1 - q) * (1 - c * q ^ k))) *
        QCalculus.phi32 (a * q) (b * q) (q ^ (k + 1)) (c * q ^ (k + 1)) (q ^ 2) q
          (c / (a * b)) +
      ∑ i ∈ Finset.Icc 1 k,
        QAnalogue.qBinom q k i *
          (TauCeti.qPochhammer c q i * TauCeti.qPochhammer a q i *
            TauCeti.qPochhammer b q i * TauCeti.qPochhammer (q ^ i) q (k - i) /
            (TauCeti.qPochhammer c q k * TauCeti.qPochhammer (c * q ^ k) q i)) *
          (a * b)⁻¹ ^ i *
          QCalculus.phi32 (a * q ^ i) (b * q ^ i) (q ^ k) (c * q ^ (k + i)) (q ^ i) q
            (c / (a * b)) =
      (TauCeti.qPochhammerInf (c / a) q * TauCeti.qPochhammerInf (c / b) q /
        (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf (c / (a * b)) q)) *
        ∑ i ∈ Finset.range (k + 1),
          QAnalogue.qBinom q k i *
            (q ^ (i.choose 2) *
              (TauCeti.qPochhammer c q i * TauCeti.qPochhammer (c / (a * b)) q i) /
              TauCeti.qPochhammer (c / b) q i) *
            (∑ j ∈ Finset.range (i + 1),
              QAnalogue.qBinom q i j * q ^ ((j : ℤ) * ((j : ℤ) - i)) *
                (-a⁻¹) ^ j * (-b⁻¹) ^ (i - j) / TauCeti.qPochhammer (c / a) q j) *
            ∑ l ∈ Finset.range (k - i + 1),
              QAnalogue.qBinom q (k - i) l *
                TauCeti.qPochhammer (c / (a * b) * q ^ i) q l * ((a * b)⁻¹) ^ (k - i - l) := by
  let f : 𝕜 → 𝕜 := fun t ↦ QCalculus.phi21 a b t q (t / (a * b))
  let g : 𝕜 → 𝕜 := fun t ↦
    (TauCeti.qPochhammerInf (a⁻¹ * t) q * TauCeti.qPochhammerInf (b⁻¹ * t) q) /
      (TauCeti.qPochhammerInf (1 * t) q * TauCeti.qPochhammerInf ((a * b)⁻¹ * t) q)
  have hcongr : (qDiffOp q)^[k] f c = (qDiffOp q)^[k] g c := by
    refine qDiffOp_iterate_congr q k hc0 hq0 fun j _ ↦ ?_
    have hc_j : ∀ m : ℕ, (q ^ j * c) * q ^ m ≠ 1 := fun m ↦ by
      rw [show q ^ j * c * q ^ m = c * q ^ (j + m) by rw [pow_add]; ring]
      exact hc (j + m)
    have hcab_j : ‖(q ^ j * c) / (a * b)‖ < 1 := by
      rw [mul_div_assoc, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg q) hq1.le)).trans_lt hcab
    have hinf_j : TauCeti.qPochhammerInf (q ^ j * c) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero hq1 hc_j
    dsimp only [f, g]
    rw [QCalculus.phi21_qGauss hq1 ha hb hcab_j hinf_j,
      show a⁻¹ * (q ^ j * c) = (q ^ j * c) / a by ring,
      show b⁻¹ * (q ^ j * c) = (q ^ j * c) / b by ring, one_mul,
      show (a * b)⁻¹ * (q ^ j * c) = (q ^ j * c) / (a * b) by ring]
  have hrhs : (qDiffOp q)^[k] g c =
      (TauCeti.qPochhammerInf (c / a) q * TauCeti.qPochhammerInf (c / b) q /
        (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf (c / (a * b)) q)) *
        ∑ i ∈ Finset.range (k + 1),
          QAnalogue.qBinom q k i *
            (q ^ (i.choose 2) *
              (TauCeti.qPochhammer c q i * TauCeti.qPochhammer (c / (a * b)) q i) /
              TauCeti.qPochhammer (c / b) q i) *
            (∑ j ∈ Finset.range (i + 1),
              QAnalogue.qBinom q i j * q ^ ((j : ℤ) * ((j : ℤ) - i)) *
                (-a⁻¹) ^ j * (-b⁻¹) ^ (i - j) / TauCeti.qPochhammer (c / a) q j) *
            ∑ l ∈ Finset.range (k - i + 1),
              QAnalogue.qBinom q (k - i) l *
                TauCeti.qPochhammer (c / (a * b) * q ^ i) q l * ((a * b)⁻¹) ^ (k - i - l) := by
    have hca' : TauCeti.qPochhammer (a⁻¹ * c) q k ≠ 0 := by
      rwa [show a⁻¹ * c = c / a by ring]
    have hcb' : TauCeti.qPochhammer (b⁻¹ * c) q k ≠ 0 := by
      rwa [show b⁻¹ * c = c / b by ring]
    have hc_inf : TauCeti.qPochhammerInf (1 * c) q ≠ 0 := by
      rw [one_mul]; exact TauCeti.qPochhammerInf_ne_zero hq1 hc
    have hcab_inf : TauCeti.qPochhammerInf ((a * b)⁻¹ * c) q ≠ 0 := by
      rw [show (a * b)⁻¹ * c = c / (a * b) by ring]
      exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hcab
    have hinf := qDiffOp_iterate_qPochhammerInf_mul_div a⁻¹ b⁻¹ 1 (a * b)⁻¹ hq1 hq0 k hc0
      hca' hcb' hc_inf hcab_inf
    dsimp only [g]
    rw [hinf, show a⁻¹ * c = c / a by ring, show b⁻¹ * c = c / b by ring, one_mul,
      show (a * b)⁻¹ * c = c / (a * b) by ring]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hj_sum : (∑ j ∈ Finset.range (i + 1),
          QAnalogue.qBinom q i j * q ^ ((j : ℤ) * ((j : ℤ) - i)) *
            ((-a⁻¹) ^ j * (-b⁻¹) ^ (i - j) / TauCeti.qPochhammer (c / a) q j)) =
        ∑ j ∈ Finset.range (i + 1),
          QAnalogue.qBinom q i j * q ^ ((j : ℤ) * ((j : ℤ) - i)) *
            (-a⁻¹) ^ j * (-b⁻¹) ^ (i - j) / TauCeti.qPochhammer (c / a) q j :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have hl_sum : (∑ l ∈ Finset.range (k - i + 1),
          QAnalogue.qBinom q (k - i) l *
            TauCeti.qPochhammer ((a * b)⁻¹ * q ^ i * c) q l * (1 : 𝕜) ^ l *
            ((a * b)⁻¹) ^ (k - i - l)) =
        ∑ l ∈ Finset.range (k - i + 1),
          QAnalogue.qBinom q (k - i) l *
            TauCeti.qPochhammer (c / (a * b) * q ^ i) q l * ((a * b)⁻¹) ^ (k - i - l) :=
      Finset.sum_congr rfl fun l _ ↦ by
        rw [one_pow, mul_one, show (a * b)⁻¹ * q ^ i * c = c / (a * b) * q ^ i by ring]
    rw [hj_sum, hl_sum]
  let F_term : ℕ → 𝕜 → 𝕜 := fun n t ↦
    (TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n / TauCeti.qPochhammer q q n) *
      (a * b)⁻¹ ^ n * (t ^ n / TauCeti.qPochhammer (1 * t) q n)
  have hf_eq : f = fun t ↦ ∑' n : ℕ, F_term n t := by
    ext t
    dsimp only [f, F_term]
    rw [QCalculus.phi21_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [one_mul, div_eq_mul_inv t (a * b), mul_pow]
    ring
  have hsum_j : ∀ j ≤ k, Summable fun n ↦ F_term n (q ^ j * c) := by
    intro j _
    have hc_j : ∀ m : ℕ, (q ^ j * c) * q ^ m ≠ 1 := fun m ↦ by
      rw [show q ^ j * c * q ^ m = c * q ^ (j + m) by rw [pow_add]; ring]
      exact hc (j + m)
    have hcab_j : ‖(q ^ j * c) / (a * b)‖ < 1 := by
      rw [mul_div_assoc, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg q) hq1.le)).trans_lt hcab
    refine (QCalculus.summable_phi21_term a b hq1 hcab_j hc_j).congr fun n ↦ ?_
    dsimp only [F_term]
    rw [one_mul, div_eq_mul_inv (q ^ j * c) (a * b), mul_pow]
    ring
  let G : ℕ → ℕ → 𝕜 := fun n i ↦
    QAnalogue.qBinom q k i *
      (TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n / TauCeti.qPochhammer c q n) *
      (a * b)⁻¹ ^ n *
      (TauCeti.qPochhammer (q ^ n) q (k - i) * TauCeti.qPochhammer c q i * (1 : 𝕜) ^ (k - i) /
        (TauCeti.qPochhammer q q (n - i) * TauCeti.qPochhammer (1 * q ^ n * c) q k)) *
      c ^ (n - i)
  let H : ℕ → ℕ → 𝕜 := fun i n ↦ if i ≤ n then G n i else 0
  have hterm_diff : ∀ n : ℕ,
      (qDiffOp q)^[k] (F_term n) c = ∑ i ∈ Finset.range (k + 1), H i n := by
    intro n
    have hqn : TauCeti.qPochhammer q q n ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 n
    have hcnk : TauCeti.qPochhammer (1 * c) q (n + k) ≠ 0 := by
      rw [one_mul]; exact qPochhammer_ne_zero_of_forall hc (n + k)
    dsimp only [F_term]
    rw [qDiffOp_iterate_const_mul,
      qDiffOp_iterate_pow_div_qPochhammer_min (1 : 𝕜) q n k hc0 hq0 hqn hcnk, one_mul]
    have hmin :
        (TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n / TauCeti.qPochhammer q q n *
            (a * b)⁻¹ ^ n) *
            ((TauCeti.qPochhammer q q n / TauCeti.qPochhammer c q n) *
              ∑ i ∈ Finset.range (min k n + 1),
                QAnalogue.qBinom q k i *
                  (TauCeti.qPochhammer (q ^ n) q (k - i) * TauCeti.qPochhammer c q i *
                    (1 : 𝕜) ^ (k - i) /
                    (TauCeti.qPochhammer q q (n - i) * TauCeti.qPochhammer (1 * q ^ n * c) q k)) *
                  c ^ (n - i)) =
          ∑ i ∈ Finset.range (min k n + 1), G n i := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [G]
      field_simp [hqn]
    rw [hmin]
    symm
    have hsub : Finset.range (min k n + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i ≤ n) h
    · intro i hi1 hi2
      rw [Finset.mem_range] at hi1 hi2
      exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : i < min k n + 1) hi2
  have hsum_0 : Summable (H 0) ∧
      (∑' n : ℕ, H 0 n) =
        ((1 - a) * (1 - b) * TauCeti.qPochhammer q q k * (c / (a * b)) /
          (TauCeti.qPochhammer c q k * (1 - q) * (1 - c * q ^ k))) *
          QCalculus.phi32 (a * q) (b * q) (q ^ (k + 1)) (c * q ^ (k + 1)) (q ^ 2) q
            (c / (a * b)) := by
    have hshift_eq : ∀ p : ℕ, H 0 (p + 1) =
        ((1 - a) * (1 - b) * TauCeti.qPochhammer q q k * (c / (a * b)) /
          (TauCeti.qPochhammer c q k * (1 - q) * (1 - c * q ^ k))) *
          QCalculus.basicHypergeomTerm ![a * q, b * q, q ^ (k + 1)]
            ![c * q ^ (k + 1), q ^ 2] q (c / (a * b)) p := fun p ↦ by
      simpa only [H, Nat.zero_le, ↓reduceIte] using qGauss_diff_term_i0 hq1 ha hb hc p
    have hb0 : ∀ j : Fin 2, ∀ m : ℕ,
        (![c * q ^ (k + 1), q ^ 2] : Fin 2 → 𝕜) j * q ^ m ≠ 1 := fun j m ↦ by
      fin_cases j
      · dsimp; rw [mul_assoc, ← pow_add]; exact hc _
      · dsimp; exact qPochhammer_pow_mul_ne_one hq1 (by omega) m
    have hsumm_phi : Summable
        (QCalculus.basicHypergeomTerm ![a * q, b * q, q ^ (k + 1)]
          ![c * q ^ (k + 1), q ^ 2] q (c / (a * b))) :=
      QCalculus.summable_basicHypergeomTerm_of_eq_succ (r := 3) (s := 2) rfl _ hq1 hcab hb0
    have hsumm_H0 : Summable (H 0) :=
      (summable_nat_add_iff 1).mp
        ((hsumm_phi.mul_left _).congr fun p ↦ (hshift_eq p).symm)
    refine ⟨hsumm_H0, ?_⟩
    have h00 : H 0 0 = 0 := by
      have hk1 : k = (k - 1) + 1 := by omega
      dsimp only [H, G]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Nat.sub_zero,
        show (q ^ 0 : 𝕜) = 1 from pow_zero q, hk1, TauCeti.qPochhammer_one_left_succ]
      simp
    rw [hsumm_H0.tsum_eq_zero_add, h00, zero_add, tsum_congr hshift_eq, tsum_mul_left,
      QCalculus.phi32_def, QCalculus.basicHypergeom_def]
  have hsum_i : ∀ i ∈ Finset.Icc 1 k, Summable (H i) ∧
      (∑' n : ℕ, H i n) =
        QAnalogue.qBinom q k i *
          (TauCeti.qPochhammer c q i * TauCeti.qPochhammer a q i *
            TauCeti.qPochhammer b q i * TauCeti.qPochhammer (q ^ i) q (k - i) /
            (TauCeti.qPochhammer c q k * TauCeti.qPochhammer (c * q ^ k) q i)) *
          (a * b)⁻¹ ^ i *
          QCalculus.phi32 (a * q ^ i) (b * q ^ i) (q ^ k) (c * q ^ (k + i)) (q ^ i) q
            (c / (a * b)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hshift_eq : ∀ m : ℕ, G (m + i) i =
        QAnalogue.qBinom q k i *
          (TauCeti.qPochhammer c q i * TauCeti.qPochhammer a q i *
            TauCeti.qPochhammer b q i * TauCeti.qPochhammer (q ^ i) q (k - i) /
            (TauCeti.qPochhammer c q k * TauCeti.qPochhammer (c * q ^ k) q i)) *
          (a * b)⁻¹ ^ i *
          QCalculus.basicHypergeomTerm ![a * q ^ i, b * q ^ i, q ^ k]
            ![c * q ^ (k + i), q ^ i] q (c / (a * b)) m := fun m ↦
      qGauss_diff_term_succ hi.1 hi.2 hq1 ha hb hc m
    have hbi : ∀ j : Fin 2, ∀ m : ℕ,
        (![c * q ^ (k + i), q ^ i] : Fin 2 → 𝕜) j * q ^ m ≠ 1 := fun j m ↦ by
      fin_cases j
      · dsimp; rw [mul_assoc, ← pow_add]; exact hc _
      · dsimp; exact qPochhammer_pow_mul_ne_one hq1 hi.1 m
    have hsumm_phi : Summable
        (QCalculus.basicHypergeomTerm ![a * q ^ i, b * q ^ i, q ^ k]
          ![c * q ^ (k + i), q ^ i] q (c / (a * b))) :=
      QCalculus.summable_basicHypergeomTerm_of_eq_succ (r := 3) (s := 2) rfl _ hq1 hcab hbi
    obtain ⟨hs, hts⟩ := tsum_ite_le_eq_tsum_add i (fun n ↦ G n i)
      ((hsumm_phi.mul_left _).congr fun m ↦ (hshift_eq m).symm)
    refine ⟨hs, ?_⟩
    rw [hts, tsum_congr hshift_eq, tsum_mul_left, QCalculus.phi32_def,
      QCalculus.basicHypergeom_def]
  have hsum_all : ∀ i ∈ Finset.range (k + 1), Summable (H i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hsum_0.1
    · exact (hsum_i i (Finset.mem_Icc.mpr ⟨hi0, Nat.lt_succ_iff.mp hi⟩)).1
  have hlhs : (qDiffOp q)^[k] f c =
      ((1 - a) * (1 - b) * TauCeti.qPochhammer q q k * (c / (a * b)) /
          (TauCeti.qPochhammer c q k * (1 - q) * (1 - c * q ^ k))) *
          QCalculus.phi32 (a * q) (b * q) (q ^ (k + 1)) (c * q ^ (k + 1)) (q ^ 2) q
            (c / (a * b)) +
        ∑ i ∈ Finset.Icc 1 k,
          QAnalogue.qBinom q k i *
            (TauCeti.qPochhammer c q i * TauCeti.qPochhammer a q i *
              TauCeti.qPochhammer b q i * TauCeti.qPochhammer (q ^ i) q (k - i) /
              (TauCeti.qPochhammer c q k * TauCeti.qPochhammer (c * q ^ k) q i)) *
            (a * b)⁻¹ ^ i *
            QCalculus.phi32 (a * q ^ i) (b * q ^ i) (q ^ k) (c * q ^ (k + i)) (q ^ i) q
              (c / (a * b)) := by
    rw [hf_eq, qDiffOp_iterate_tsum q (fun n t ↦ F_term n t) k hc0 hq0 hsum_j,
      tsum_congr hterm_diff, Summable.tsum_finsetSum hsum_all,
      sum_range_succ_eq_zero_add_Icc _ hk, hsum_0.2]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ (hsum_i i hi).2
  exact hlhs.symm.trans (hcongr.trans hrhs)

end QGaussDiff

/-! ### Section 5.3: Jackson's Transformation and Repaired Theorem 16 -/

section JacksonTransform

private lemma jackson_q_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (a b c z : 𝕜) (hz : ‖z‖ < 1) (hb : b ≠ 0)
    (hc : ∀ n : ℕ, c * (0 : 𝕜) ^ n ≠ 1) (haz : ∀ n : ℕ, a * z * (0 : 𝕜) ^ n ≠ 1) :
    QCalculus.phi21 a b c 0 z =
      (TauCeti.qPochhammerInf (a * z) 0 / TauCeti.qPochhammerInf z 0) *
        phi22 a (c / b) c (a * z) 0 (b * z) := by
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr (by simpa using (hc 0).symm)
  have h1az : 1 - a * z ≠ 0 := sub_ne_zero.mpr (by simpa using (haz 0).symm)
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hz
  have hsumm : Summable fun n : ℕ ↦
      TauCeti.qPochhammer a 0 n * TauCeti.qPochhammer b 0 n /
        (TauCeti.qPochhammer 0 0 n * TauCeti.qPochhammer c 0 n) * z ^ n :=
    QCalculus.summable_phi21_term a b (by simp) hz hc
  have hlhs : QCalculus.phi21 a b c 0 z = 1 + (1 - a) * (1 - b) * z / ((1 - c) * (1 - z)) := by
    rw [QCalculus.phi21_eq_tsum, hsumm.tsum_eq_zero_add]
    simp only [TauCeti.qPochhammer_zero, mul_one, div_one, pow_zero]
    have hshift : (fun m : ℕ ↦ TauCeti.qPochhammer a 0 (m + 1) * TauCeti.qPochhammer b 0 (m + 1) /
        (TauCeti.qPochhammer 0 0 (m + 1) * TauCeti.qPochhammer c 0 (m + 1)) * z ^ (m + 1)) =
        fun m : ℕ ↦ ((1 - a) * (1 - b) * z / (1 - c)) * z ^ m := by
      ext m
      simp only [TauCeti.qPochhammer_zero_right_succ, sub_zero, one_mul, pow_succ']
      ring
    rw [hshift, tsum_mul_left, tsum_geometric_of_norm_lt_one hz]
    field_simp [h1c, h1z]
  have hrhs : (TauCeti.qPochhammerInf (a * z) 0 / TauCeti.qPochhammerInf z 0) *
      phi22 a (c / b) c (a * z) 0 (b * z) =
      (1 - a * z) / (1 - z) *
        (1 - (1 - a) * (1 - c / b) * b * z / ((1 - c) * (1 - a * z))) := by
    rw [TauCeti.qPochhammerInf_zero_right, TauCeti.qPochhammerInf_zero_right, phi22_eq_tsum,
      tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_succ, TauCeti.qPochhammer_zero,
        TauCeti.qPochhammer_one, pow_zero, pow_one, mul_one, div_one]
      rw [show (1 : ℕ).choose 2 = 0 from rfl, pow_zero, mul_one]
      congr 1; ring
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have hpos : 0 < n.choose 2 := Nat.choose_pos hn
      simp [zero_pow hpos.ne']
  rw [hlhs, hrhs]
  field_simp [hb, h1c, h1az, h1z]
  ring

private lemma jackson_row_sum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a b c q z : 𝕜) (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hc : ∀ k : ℕ, c * q ^ k ≠ 1) (haz : ∀ k : ℕ, a * z * q ^ k ≠ 1) (n : ℕ) :
    (∑' m : ℕ, (TauCeti.qPochhammer a q (n + m) /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m * TauCeti.qPochhammer c q n)) *
        TauCeti.qPochhammer (c / b) q n * (-1 : 𝕜) ^ n * q ^ (n.choose 2) *
        b ^ n * z ^ (n + m)) =
      (TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q) *
        ((TauCeti.qPochhammer a q n * TauCeti.qPochhammer (c / b) q n /
          (TauCeti.qPochhammer q q n *
            (TauCeti.qPochhammer c q n * TauCeti.qPochhammer (a * z) q n))) *
          ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) * (b * z) ^ n) := by
  have hz_inf : TauCeti.qPochhammerInf z q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz
  have haz_n : TauCeti.qPochhammer (a * z) q n ≠ 0 := qPochhammer_ne_zero_of_forall haz n
  have hqn : TauCeti.qPochhammer q q n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  have hcn : TauCeti.qPochhammer c q n ≠ 0 := qPochhammer_ne_zero_of_forall hc n
  have hfactor : (fun m : ℕ ↦ (TauCeti.qPochhammer a q (n + m) /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m * TauCeti.qPochhammer c q n)) *
        TauCeti.qPochhammer (c / b) q n * (-1 : 𝕜) ^ n * q ^ (n.choose 2) * b ^ n * z ^ (n + m)) =
      fun m : ℕ ↦ ((TauCeti.qPochhammer a q n * TauCeti.qPochhammer (c / b) q n /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer c q n)) *
        ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) * (b * z) ^ n) *
        (TauCeti.qPochhammer (a * q ^ n) q m / TauCeti.qPochhammer q q m * z ^ m) := by
    ext m
    rw [TauCeti.qPochhammer_add, pow_add, mul_pow]
    field_simp [hqn, hcn]
  have hinf_shift : TauCeti.qPochhammerInf (a * q ^ n * z) q =
      TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammer (a * z) q n := by
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * z) n
    rw [show a * z * q ^ n = a * q ^ n * z by ring] at hfac
    exact eq_div_of_mul_eq haz_n (by rw [mul_comm, ← hfac])
  rw [hfactor, tsum_mul_left, QCalculus.tsum_qBinomial (a * q ^ n) hq hz, hinf_shift]
  field_simp [hqn, hcn, haz_n, hz_inf]

private lemma jackson_antidiag_sum {𝕜 : Type*} [NormedField 𝕜]
    (a b c q z : 𝕜) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hb : b ≠ 0)
    (hc : ∀ k : ℕ, c * q ^ k ≠ 1) (k : ℕ) :
    (∑ n ∈ Finset.range (k + 1),
        (TauCeti.qPochhammer a q (n + (k - n)) /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (k - n) *
            TauCeti.qPochhammer c q n)) *
          TauCeti.qPochhammer (c / b) q n * (-1 : 𝕜) ^ n * q ^ (n.choose 2) *
          b ^ n * z ^ (n + (k - n))) =
      TauCeti.qPochhammer a q k * TauCeti.qPochhammer b q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer c q k) * z ^ k := by
  have hqk : TauCeti.qPochhammer q q k ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 k
  have hck : TauCeti.qPochhammer c q k ≠ 0 := qPochhammer_ne_zero_of_forall hc k
  have hrew : (∑ n ∈ Finset.range (k + 1),
        (TauCeti.qPochhammer a q (n + (k - n)) /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (k - n) *
            TauCeti.qPochhammer c q n)) *
          TauCeti.qPochhammer (c / b) q n * (-1 : 𝕜) ^ n * q ^ (n.choose 2) *
          b ^ n * z ^ (n + (k - n))) =
      (TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k) *
        ∑ n ∈ Finset.range (k + 1),
          TauCeti.qPochhammer ((q ^ k)⁻¹) q n * TauCeti.qPochhammer (c / b) q n /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer c q n) * (b * q ^ k) ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnk : n ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hqn : TauCeti.qPochhammer q q n ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 n
    have hqkn : TauCeti.qPochhammer q q (k - n) ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 (k - n)
    have hcn : TauCeti.qPochhammer c q n ≠ 0 := qPochhammer_ne_zero_of_forall hc n
    have hinv := QCalculus.qPochhammer_inv_pow_mul hq0 hnk
    rw [Nat.add_sub_cancel' hnk, mul_pow, ← pow_mul, mul_comm k n]
    calc (TauCeti.qPochhammer a q k /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (k - n) *
              TauCeti.qPochhammer c q n)) *
            TauCeti.qPochhammer (c / b) q n * (-1 : 𝕜) ^ n * q ^ (n.choose 2) * b ^ n * z ^ k
        = (TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k) *
            ((-1 : 𝕜) ^ n * q ^ (n.choose 2) * TauCeti.qPochhammer q q k *
              TauCeti.qPochhammer (c / b) q n /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (k - n) *
                TauCeti.qPochhammer c q n)) * b ^ n := by
          field_simp [hqk, hqn, hqkn, hcn]
      _ = (TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k) *
            ((TauCeti.qPochhammer ((q ^ k)⁻¹) q n * TauCeti.qPochhammer q q (k - n) *
                q ^ (k * n)) * TauCeti.qPochhammer (c / b) q n /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (k - n) *
                TauCeti.qPochhammer c q n)) * b ^ n := by rw [← hinv]
      _ = _ := by
        rw [mul_comm k n]
        field_simp [hqk, hqn, hqkn, hcn]
  rw [hrew]
  have hinner : (∑ n ∈ Finset.range (k + 1),
        TauCeti.qPochhammer ((q ^ k)⁻¹) q n * TauCeti.qPochhammer (c / b) q n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer c q n) * (b * q ^ k) ^ n) =
      TauCeti.qPochhammer b q k / TauCeti.qPochhammer c q k := by
    by_cases hc0 : c = 0
    · subst hc0
      simp only [zero_div, TauCeti.qPochhammer_zero_left, mul_one, div_one]
      rw [QCalculus.qPochhammer_eq_sum_qBinom b q k]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnk : n ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      have hqn : TauCeti.qPochhammer q q n ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 n
      have hqkn : TauCeti.qPochhammer q q (k - n) ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 (k - n)
      have hinv := QCalculus.qPochhammer_inv_pow_mul hq0 hnk
      rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq1 hnk, mul_pow, ← pow_mul]
      calc TauCeti.qPochhammer ((q ^ k)⁻¹) q n / TauCeti.qPochhammer q q n *
            (b ^ n * q ^ (k * n))
          = (TauCeti.qPochhammer ((q ^ k)⁻¹) q n * TauCeti.qPochhammer q q (k - n) *
              q ^ (k * n)) * b ^ n /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (k - n)) := by
            field_simp [hqn, hqkn]
        _ = (-1 : 𝕜) ^ n * q ^ (n.choose 2) * TauCeti.qPochhammer q q k * b ^ n /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q (k - n)) := by rw [hinv]
        _ = _ := by field_simp [hqn, hqkn]
    · have hcb0 : c / b ≠ 0 := div_ne_zero hc0 hb
      have hcv := QCalculus.sum_qChuVandermonde hq0 hcb0 hqk hck
      rwa [show c * q ^ k / (c / b) = b * q ^ k by field_simp [hc0, hb],
        show c / (c / b) = b by field_simp [hc0, hb]] at hcv
  rw [hinner]
  field_simp [hqk, hck]

/-- **Jackson's transformation formula** (`Eq. 726`, `main.tex:725-733`):
$${}_2\phi_1\left(\begin{array}{c} a, b \\ c \end{array}; q, z\right) =
\frac{(a z; q)_\infty}{(z; q)_\infty}
{}_2\phi_2\left(\begin{array}{c} a, c / b \\ c, a z \end{array}; q, b z\right).$$ -/
theorem jackson_phi21_eq_phi22 {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (a b c q z : 𝕜) (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hb : b ≠ 0)
    (hc : ∀ n : ℕ, c * q ^ n ≠ 1) (haz : ∀ n : ℕ, a * z * q ^ n ≠ 1) :
    QCalculus.phi21 a b c q z =
      (TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q) *
        phi22 a (c / b) c (a * z) q (b * z) := by
  by_cases hq0 : q = 0
  · subst hq0; exact jackson_q_zero a b c z hz hb hc haz
  · let F : ℕ → ℕ → 𝕜 := fun n m ↦
      (TauCeti.qPochhammer a q (n + m) /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer q q m * TauCeti.qPochhammer c q n)) *
        TauCeti.qPochhammer (c / b) q n * (-1 : 𝕜) ^ n * q ^ (n.choose 2) *
        b ^ n * z ^ (n + m)
    obtain ⟨δq, hδq_pos, hδq⟩ :=
      exists_pos_le_norm_qPochhammer (d := q) hq (fun k ↦ by
        intro h1
        have hlt : ‖q * q ^ k‖ < 1 := by
          rw [← pow_succ', norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq k.succ_ne_zero
        rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt)
    obtain ⟨δc, hδc_pos, hδc⟩ := exists_pos_le_norm_qPochhammer (d := c) hq hc
    let C : ℝ := Real.exp (‖a‖ / (1 - ‖q‖)) * Real.exp (‖c / b‖ / (1 - ‖q‖)) *
      (δq⁻¹ * δq⁻¹ * δc⁻¹)
    have hprod_sum : Summable fun p : ℕ × ℕ ↦
        (C * (‖q‖ ^ (p.1.choose 2) * ‖b * z‖ ^ p.1)) * ‖z‖ ^ p.2 :=
      ((summable_norm_pow_choose_two_mul_pow' hq (b * z)).mul_left C).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg z) hz)
        (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    have hF_sum : Summable (Function.uncurry F) := by
      refine Summable.of_norm_bounded hprod_sum fun p ↦ ?_
      dsimp only [Function.uncurry, F]
      have ha_le := QCalculus.norm_qPochhammer_le_exp a hq (p.1 + p.2)
      have hcb_le := QCalculus.norm_qPochhammer_le_exp (c / b) hq p.1
      have hqp1_inv : ‖TauCeti.qPochhammer q q p.1‖⁻¹ ≤ δq⁻¹ :=
        inv_anti₀ hδq_pos (hδq p.1)
      have hqp2_inv : ‖TauCeti.qPochhammer q q p.2‖⁻¹ ≤ δq⁻¹ :=
        inv_anti₀ hδq_pos (hδq p.2)
      have hcp1_inv : ‖TauCeti.qPochhammer c q p.1‖⁻¹ ≤ δc⁻¹ :=
        inv_anti₀ hδc_pos (hδc p.1)
      have hnorm : ‖TauCeti.qPochhammer a q (p.1 + p.2) /
            (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q p.2 *
              TauCeti.qPochhammer c q p.1) *
            TauCeti.qPochhammer (c / b) q p.1 * (-1 : 𝕜) ^ p.1 * q ^ (p.1.choose 2) *
            b ^ p.1 * z ^ (p.1 + p.2)‖ =
          (‖TauCeti.qPochhammer a q (p.1 + p.2)‖ *
              ‖TauCeti.qPochhammer (c / b) q p.1‖ *
              (‖TauCeti.qPochhammer q q p.1‖⁻¹ * ‖TauCeti.qPochhammer q q p.2‖⁻¹ *
                ‖TauCeti.qPochhammer c q p.1‖⁻¹)) *
            (‖q‖ ^ (p.1.choose 2) * ‖b * z‖ ^ p.1) * ‖z‖ ^ p.2 := by
        simp only [norm_mul, norm_inv, norm_pow, norm_neg, norm_one, one_pow,
          div_eq_mul_inv, mul_inv, pow_add]
        ring
      rw [hnorm]
      have h12 : ‖TauCeti.qPochhammer a q (p.1 + p.2)‖ *
          ‖TauCeti.qPochhammer (c / b) q p.1‖ ≤
          Real.exp (‖a‖ / (1 - ‖q‖)) * Real.exp (‖c / b‖ / (1 - ‖q‖)) :=
        mul_le_mul ha_le hcb_le (norm_nonneg _) (Real.exp_nonneg _)
      have h34 : ‖TauCeti.qPochhammer q q p.1‖⁻¹ * ‖TauCeti.qPochhammer q q p.2‖⁻¹ ≤
          δq⁻¹ * δq⁻¹ :=
        mul_le_mul hqp1_inv hqp2_inv (by positivity) (by positivity)
      have h345 : ‖TauCeti.qPochhammer q q p.1‖⁻¹ * ‖TauCeti.qPochhammer q q p.2‖⁻¹ *
          ‖TauCeti.qPochhammer c q p.1‖⁻¹ ≤ δq⁻¹ * δq⁻¹ * δc⁻¹ :=
        mul_le_mul h34 hcp1_inv (by positivity) (by positivity)
      have hC_le : ‖TauCeti.qPochhammer a q (p.1 + p.2)‖ *
          ‖TauCeti.qPochhammer (c / b) q p.1‖ *
          (‖TauCeti.qPochhammer q q p.1‖⁻¹ * ‖TauCeti.qPochhammer q q p.2‖⁻¹ *
            ‖TauCeti.qPochhammer c q p.1‖⁻¹) ≤ C :=
        mul_le_mul h12 h345 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_le (by positivity)) (by positivity)
    have hrhs : (∑' n : ℕ, ∑' m : ℕ, F n m) =
        (TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q) *
          phi22 a (c / b) c (a * z) q (b * z) := by
      rw [tsum_congr (jackson_row_sum a b c q z hq hz hc haz), tsum_mul_left, ← phi22_eq_tsum]
    have hlhs : (∑' n : ℕ, ∑' m : ℕ, F n m) = QCalculus.phi21 a b c q z := by
      rw [tsum_prod_eq_tsum_sum_range F hF_sum]
      have hfiber : (fun k : ℕ ↦ ∑ n ∈ Finset.range (k + 1), F n (k - n)) =
          fun k : ℕ ↦ TauCeti.qPochhammer a q k * TauCeti.qPochhammer b q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer c q k) * z ^ k := by
        ext k
        exact jackson_antidiag_sum a b c q z hq0 hq hb hc k
      rw [hfiber, ← QCalculus.phi21_eq_tsum]
    exact hlhs.symm.trans hrhs

private lemma jackson_diff_term_i0_alg {𝕜 : Type*} [Field 𝕜]
    {da dcb daz dq dck Pa Pcb Pqk1 Pqk Pqp Pazq Pck Pck1 Pq2 sgn qch qp bp zp b z : 𝕜} :
    (da * Pa / (daz * Pazq * (Pck * dck * Pck1))) *
        (sgn * (-1) * (qch * qp)) * (bp * zp * (b * z)) *
        (dcb * Pcb * (Pqk * Pqk1 / Pqp / (dq * Pq2))) =
      -(Pqk * da * dcb * b * z / (Pck * dq * daz * dck)) *
        (Pa * Pcb * Pqk1 / (Pqp * (Pazq * Pck1 * Pq2)) * (sgn * qch) * (qp * bp * zp)) := by
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma jackson_diff_term_succ_alg {𝕜 : Type*} [Field 𝕜]
    {Pai Paqm Pazi Pazim Pck Pcki Pckim negm qchm qchi qim bm zm zi qB Pcbm Pci Pqiki Pqkm Pqim
      Pqm : 𝕜} :
    (Pai * Paqm / (Pazi * Pazim * (Pck * Pcki * Pckim))) *
        (negm * (qchm * (qchi * qchi) * qim)) * (bm * zm * zi) *
        (qB * Pcbm * (Pci * (Pqiki * Pqkm / Pqim) / Pqm)) =
      (Pqiki / Pck * qB * (qchi * qchi) * (Pai * Pci / (Pazi * Pcki)) * zi) *
        (Paqm * Pcbm * Pqkm / (Pqm * (Pazim * Pckim * Pqim)) *
          (negm * qchm) * (qim * bm * zm)) := by
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma jackson_diff_term_i0 {𝕜 : Type*} [NormedField 𝕜] {a b c q z : 𝕜} {k : ℕ}
    (hq1 : ‖q‖ < 1) (p : ℕ) :
    (TauCeti.qPochhammer a q (p + 1) /
          (TauCeti.qPochhammer (a * z) q (p + 1) * TauCeti.qPochhammer c q (p + 1 + k))) *
        ((-1 : 𝕜) ^ (p + 1) * q ^ ((p + 1).choose 2)) * (b * z) ^ (p + 1) *
        (QAnalogue.qBinom q k 0 * q ^ ((0 : ℕ).choose 2) * (-b⁻¹) ^ 0 * (1 : 𝕜) ^ (k - 0) *
          TauCeti.qPochhammer (b⁻¹ * q ^ 0 * c) q (p + 1 - 0) *
          (TauCeti.qPochhammer c q 0 * TauCeti.qPochhammer (q ^ (p + 1)) q (k - 0) /
            TauCeti.qPochhammer q q (p + 1 - 0))) =
      -((TauCeti.qPochhammer q q k * (1 - a) * (1 - c / b) * b * z) /
          (TauCeti.qPochhammer c q k * (1 - q) * (1 - a * z) * (1 - c * q ^ k))) *
        QCalculus.basicHypergeomTerm ![a * q, c * q / b, q ^ (k + 1)]
          ![a * z * q, c * q ^ (k + 1), q ^ 2] q (q * b * z) p := by
  have hqp : TauCeti.qPochhammer q q p ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 p
  have hqshift : TauCeti.qPochhammer (q ^ (p + 1)) q k =
      TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ (k + 1)) q p /
        TauCeti.qPochhammer q q p :=
    eq_div_of_mul_eq hqp (by rw [mul_comm]; exact qPochhammer_pow_succ_shift q p k)
  have hc_merge : TauCeti.qPochhammer c q (p + 1 + k) =
      TauCeti.qPochhammer c q k * (1 - c * q ^ k) *
        TauCeti.qPochhammer (c * q ^ (k + 1)) q p := by
    rw [show p + 1 + k = k + 1 + p by omega,
      TauCeti.qPochhammer_add c q (k + 1) p, TauCeti.qPochhammer_succ c q k]
  have hch : (p + 1).choose 2 = p.choose 2 + p := by
    rw [Nat.choose_succ_succ' p 1, Nat.choose_one_right, add_comm]
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_three, Fin.prod_univ_three,
    show ((1 : ℤ) + (3 : ℕ) - (3 : ℕ)) = 1 from rfl, zpow_one,
    show (0 : ℕ).choose 2 = 0 from rfl]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, QAnalogue.qBinom_zero_right, TauCeti.qPochhammer_zero,
    Nat.sub_zero, pow_zero, one_pow, mul_one, one_mul]
  rw [TauCeti.qPochhammer_succ_left a q p, TauCeti.qPochhammer_succ_left (a * z) q p,
    TauCeti.qPochhammer_succ_left q q p, ← sq,
    show b⁻¹ * c = c / b by ring, TauCeti.qPochhammer_succ_left (c / b) q p,
    show c / b * q = c * q / b by ring, hqshift, hc_merge, hch, pow_add q (p.choose 2) p,
    pow_succ (-1 : 𝕜) p, pow_succ (b * z) p,
    show (b * z) ^ p = b ^ p * z ^ p from mul_pow b z p,
    show (q * b * z) ^ p = q ^ p * b ^ p * z ^ p by rw [mul_pow, mul_pow]]
  exact jackson_diff_term_i0_alg

private lemma jackson_diff_term_succ {𝕜 : Type*} [NormedField 𝕜] {a b c q z : 𝕜} {k i : ℕ}
    (hi : 1 ≤ i) (hik : i ≤ k) (hq1 : ‖q‖ < 1) (hb0 : b ≠ 0) (m : ℕ) :
    (TauCeti.qPochhammer a q (m + i) /
          (TauCeti.qPochhammer (a * z) q (m + i) * TauCeti.qPochhammer c q (m + i + k))) *
        ((-1 : 𝕜) ^ (m + i) * q ^ ((m + i).choose 2)) * (b * z) ^ (m + i) *
        (QAnalogue.qBinom q k i * q ^ (i.choose 2) * (-b⁻¹) ^ i * (1 : 𝕜) ^ (k - i) *
          TauCeti.qPochhammer (b⁻¹ * q ^ i * c) q (m + i - i) *
          (TauCeti.qPochhammer c q i * TauCeti.qPochhammer (q ^ (m + i)) q (k - i) /
            TauCeti.qPochhammer q q (m + i - i))) =
      ((TauCeti.qPochhammer (q ^ i) q (k - i) / TauCeti.qPochhammer c q k) *
          QAnalogue.qBinom q k i * q ^ (2 * i.choose 2) *
          (TauCeti.qPochhammer a q i * TauCeti.qPochhammer c q i /
            (TauCeti.qPochhammer (a * z) q i * TauCeti.qPochhammer (c * q ^ k) q i)) *
          z ^ i) *
        QCalculus.basicHypergeomTerm ![a * q ^ i, c * q ^ i / b, q ^ k]
          ![a * z * q ^ i, c * q ^ (k + i), q ^ i] q (q ^ i * b * z) m := by
  have hqim : TauCeti.qPochhammer (q ^ i) q m ≠ 0 := qPochhammer_self_pow_ne_zero hq1 hi m
  have hq_shift : TauCeti.qPochhammer (q ^ (m + i)) q (k - i) =
      TauCeti.qPochhammer (q ^ i) q (k - i) * TauCeti.qPochhammer (q ^ k) q m /
        TauCeti.qPochhammer (q ^ i) q m :=
    eq_div_of_mul_eq hqim (by rw [mul_comm]; exact qPochhammer_pow_shift_mul q hik m)
  have hc_merge : TauCeti.qPochhammer c q (m + i + k) =
      TauCeti.qPochhammer c q k * TauCeti.qPochhammer (c * q ^ k) q i *
        TauCeti.qPochhammer (c * q ^ (k + i)) q m := by
    rw [show m + i + k = k + i + m by omega, TauCeti.qPochhammer_add c q (k + i) m,
      TauCeti.qPochhammer_add c q k i]
  have hch : (m + i).choose 2 = m.choose 2 + i.choose 2 + m * i := choose_two_add m i
  have hneg1 : (-1 : 𝕜) ^ i * (-1 : 𝕜) ^ i = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hbbinv : b ^ i * (b⁻¹) ^ i = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hb0, one_pow]
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_three, Fin.prod_univ_three,
    show ((1 : ℤ) + (3 : ℕ) - (3 : ℕ)) = 1 from rfl, zpow_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Nat.add_sub_cancel, one_pow, mul_one]
  rw [add_comm m i, TauCeti.qPochhammer_add a q i m, TauCeti.qPochhammer_add (a * z) q i m,
    add_comm i m, hc_merge, hq_shift, hch, pow_add q (m.choose 2 + i.choose 2) (m * i),
    pow_add q (m.choose 2) (i.choose 2), two_mul (i.choose 2),
    pow_add q (i.choose 2) (i.choose 2),
    show q ^ (m * i) = (q ^ i) ^ m by rw [mul_comm, pow_mul],
    pow_add (-1 : 𝕜) m i, pow_add (b * z) m i, mul_pow, mul_pow, mul_pow,
    show (-b⁻¹) ^ i = (-1 : 𝕜) ^ i * (b⁻¹) ^ i by rw [neg_eq_neg_one_mul, mul_pow],
    show b⁻¹ * q ^ i * c = c * q ^ i / b by ring]
  have hcancel : (TauCeti.qPochhammer a q i * TauCeti.qPochhammer (a * q ^ i) q m /
        (TauCeti.qPochhammer (a * z) q i * TauCeti.qPochhammer (a * z * q ^ i) q m *
          (TauCeti.qPochhammer c q k * TauCeti.qPochhammer (c * q ^ k) q i *
            TauCeti.qPochhammer (c * q ^ (k + i)) q m))) *
        ((-1 : 𝕜) ^ m * (-1 : 𝕜) ^ i *
          (q ^ m.choose 2 * q ^ i.choose 2 * (q ^ i) ^ m)) *
        (b ^ m * z ^ m * (b ^ i * z ^ i)) *
        (QAnalogue.qBinom q k i * q ^ i.choose 2 * ((-1 : 𝕜) ^ i * (b⁻¹) ^ i) *
          TauCeti.qPochhammer (c * q ^ i / b) q m *
          (TauCeti.qPochhammer c q i *
            (TauCeti.qPochhammer (q ^ i) q (k - i) * TauCeti.qPochhammer (q ^ k) q m /
              TauCeti.qPochhammer (q ^ i) q m) /
            TauCeti.qPochhammer q q m)) =
      (TauCeti.qPochhammer a q i * TauCeti.qPochhammer (a * q ^ i) q m /
        (TauCeti.qPochhammer (a * z) q i * TauCeti.qPochhammer (a * z * q ^ i) q m *
          (TauCeti.qPochhammer c q k * TauCeti.qPochhammer (c * q ^ k) q i *
            TauCeti.qPochhammer (c * q ^ (k + i)) q m))) *
        ((-1 : 𝕜) ^ m * ((-1 : 𝕜) ^ i * (-1 : 𝕜) ^ i) *
          (q ^ m.choose 2 * (q ^ i.choose 2 * q ^ i.choose 2) * (q ^ i) ^ m)) *
        (b ^ m * z ^ m * ((b ^ i * (b⁻¹) ^ i) * z ^ i)) *
        (QAnalogue.qBinom q k i * TauCeti.qPochhammer (c * q ^ i / b) q m *
          (TauCeti.qPochhammer c q i *
            (TauCeti.qPochhammer (q ^ i) q (k - i) * TauCeti.qPochhammer (q ^ k) q m /
              TauCeti.qPochhammer (q ^ i) q m) /
            TauCeti.qPochhammer q q m)) := by ring
  rw [hcancel, hneg1, hbbinv, mul_one, one_mul,
    show (q ^ i * b) ^ m = (q ^ i) ^ m * b ^ m from mul_pow (q ^ i) b m]
  exact jackson_diff_term_succ_alg

/-- **Repaired Theorem 16 (unisolated form)** (`main.tex:735-753`): iterated $q$-differentiation
of Jackson's transformation with respect to $c$. -/
theorem qDiffOp_iterate_jackson_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {a b c q z : 𝕜} {k : ℕ} (hk : 1 ≤ k) (hc0 : c ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hz : ‖z‖ < 1) (hb0 : b ≠ 0) (hc : ∀ m : ℕ, c * q ^ m ≠ 1)
    (haz : ∀ m : ℕ, a * z * q ^ m ≠ 1) :
    ((1 - a) * (1 - b) * TauCeti.qPochhammer q q k * z /
        (TauCeti.qPochhammer c q (k + 1) * (1 - q))) *
        QCalculus.phi32 (a * q) (b * q) (q ^ (k + 1)) (c * q ^ (k + 1)) (q ^ 2) q z =
      (TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q) *
        (-((TauCeti.qPochhammer q q k * (1 - a) * (1 - c / b) * b * z) /
            (TauCeti.qPochhammer c q k * (1 - q) * (1 - a * z) * (1 - c * q ^ k))) *
          phi33 (a * q) (c * q / b) (q ^ (k + 1)) (a * z * q) (c * q ^ (k + 1)) (q ^ 2) q
            (q * b * z) +
          ∑ i ∈ Finset.Icc 1 k,
            (TauCeti.qPochhammer (q ^ i) q (k - i) / TauCeti.qPochhammer c q k) *
              QAnalogue.qBinom q k i * q ^ (2 * i.choose 2) *
              (TauCeti.qPochhammer a q i * TauCeti.qPochhammer c q i /
                (TauCeti.qPochhammer (a * z) q i * TauCeti.qPochhammer (c * q ^ k) q i)) *
              z ^ i *
              phi33 (a * q ^ i) (c * q ^ i / b) (q ^ k) (a * z * q ^ i) (c * q ^ (k + i))
                (q ^ i) q (q ^ i * b * z)) := by
  let f : 𝕜 → 𝕜 := fun t ↦ QCalculus.phi21 a b t q z
  let g : 𝕜 → 𝕜 := fun t ↦
    (TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q) *
      phi22 a (t / b) t (a * z) q (b * z)
  have hcongr : (qDiffOp q)^[k] f c = (qDiffOp q)^[k] g c := by
    refine qDiffOp_iterate_congr q k hc0 hq0 fun j _ ↦ ?_
    have hc_j : ∀ m : ℕ, (q ^ j * c) * q ^ m ≠ 1 := fun m ↦ by
      rw [show q ^ j * c * q ^ m = c * q ^ (j + m) by rw [pow_add]; ring]
      exact hc (j + m)
    exact jackson_phi21_eq_phi22 a b (q ^ j * c) q z hq1 hz hb0 hc_j haz
  have hlhs : (qDiffOp q)^[k] f c =
      ((1 - a) * (1 - b) * TauCeti.qPochhammer q q k * z /
          (TauCeti.qPochhammer c q (k + 1) * (1 - q))) *
        QCalculus.phi32 (a * q) (b * q) (q ^ (k + 1)) (c * q ^ (k + 1)) (q ^ 2) q z :=
    qDiffOp_iterate_phi21 a b hk hc0 hq0 hq1 hz hc
  let J_term : ℕ → 𝕜 → 𝕜 := fun n t ↦
    (TauCeti.qPochhammer a q n /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (a * z) q n)) *
      ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) * (b * z) ^ n *
      (TauCeti.qPochhammer (b⁻¹ * t) q n / TauCeti.qPochhammer (1 * t) q n)
  have hphi22_eq :
      (fun t ↦ phi22 a (t / b) t (a * z) q (b * z)) = fun t ↦ ∑' n : ℕ, J_term n t := by
    ext t
    rw [phi22_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    dsimp only [J_term]
    rw [one_mul, show b⁻¹ * t = t / b by ring]
    ring
  have hsum_j : ∀ j ≤ k, Summable fun n ↦ J_term n (q ^ j * c) := by
    intro j _
    have hbj : ∀ r' : Fin 2, ∀ m : ℕ,
        (![q ^ j * c, a * z] : Fin 2 → 𝕜) r' * q ^ m ≠ 1 := fun r' m ↦ by
      fin_cases r'
      · dsimp; rw [mul_assoc, mul_left_comm (q ^ j) c, ← pow_add]; exact hc (j + m)
      · dsimp; exact haz m
    have hs := QCalculus.summable_basicHypergeomTerm_of_le (r := 2) (s := 2) le_rfl
      ![a, (q ^ j * c) / b] hq1 hbj (b * z)
    refine hs.congr fun n ↦ ?_
    rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_two,
      show ((1 : ℤ) + (2 : ℕ) - (2 : ℕ)) = 1 from rfl, zpow_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [J_term]
    rw [one_mul, show b⁻¹ * (q ^ j * c) = (q ^ j * c) / b by ring]
    ring
  let G : ℕ → ℕ → 𝕜 := fun n i ↦
    (TauCeti.qPochhammer a q n /
        (TauCeti.qPochhammer (a * z) q n * TauCeti.qPochhammer c q (n + k))) *
      ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) * (b * z) ^ n *
      (QAnalogue.qBinom q k i * q ^ (i.choose 2) * (-b⁻¹) ^ i * (1 : 𝕜) ^ (k - i) *
        TauCeti.qPochhammer (b⁻¹ * q ^ i * c) q (n - i) *
        (TauCeti.qPochhammer c q i * TauCeti.qPochhammer (q ^ n) q (k - i) /
          TauCeti.qPochhammer q q (n - i)))
  let H : ℕ → ℕ → 𝕜 := fun i n ↦ if i ≤ n then G n i else 0
  have hterm_diff : ∀ n : ℕ,
      (qDiffOp q)^[k] (J_term n) c = ∑ i ∈ Finset.range (k + 1), H i n := by
    intro n
    have hqn : TauCeti.qPochhammer q q n ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 n
    have hcnk : TauCeti.qPochhammer (1 * c) q (n + k) ≠ 0 := by
      rw [one_mul]; exact qPochhammer_ne_zero_of_forall hc (n + k)
    dsimp only [J_term]
    rw [qDiffOp_iterate_const_mul,
      qDiffOp_iterate_qPochhammer_div_min' b⁻¹ 1 q n k hc0 hq0 hqn hcnk, one_mul]
    have hmin :
        ((TauCeti.qPochhammer a q n /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (a * z) q n)) *
            ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) * (b * z) ^ n) *
            ((TauCeti.qPochhammer q q n / TauCeti.qPochhammer c q (n + k)) *
              ∑ i ∈ Finset.range (min k n + 1),
                QAnalogue.qBinom q k i * q ^ (i.choose 2) * (-b⁻¹) ^ i * (1 : 𝕜) ^ (k - i) *
                  TauCeti.qPochhammer (b⁻¹ * q ^ i * c) q (n - i) *
                  (TauCeti.qPochhammer c q i * TauCeti.qPochhammer (q ^ n) q (k - i) /
                    TauCeti.qPochhammer q q (n - i))) =
          ∑ i ∈ Finset.range (min k n + 1), G n i := by
      have hpre :
          ((TauCeti.qPochhammer a q n /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (a * z) q n)) *
              ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) * (b * z) ^ n) *
              (TauCeti.qPochhammer q q n / TauCeti.qPochhammer c q (n + k)) =
            (TauCeti.qPochhammer a q n /
              (TauCeti.qPochhammer (a * z) q n * TauCeti.qPochhammer c q (n + k))) *
              ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) * (b * z) ^ n := by
        have hq_div : TauCeti.qPochhammer q q n * (TauCeti.qPochhammer q q n)⁻¹ = 1 :=
          mul_inv_cancel₀ hqn
        simp only [div_eq_mul_inv, mul_inv]
        calc _ = (TauCeti.qPochhammer q q n * (TauCeti.qPochhammer q q n)⁻¹) *
              (TauCeti.qPochhammer a q n *
                ((TauCeti.qPochhammer c q (n + k))⁻¹ * (TauCeti.qPochhammer (a * z) q n)⁻¹) *
                ((-1 : 𝕜) ^ n * q ^ n.choose 2) * (b * z) ^ n) := by ring
          _ = _ := by rw [hq_div, one_mul]; ring
      rw [← mul_assoc, hpre, Finset.mul_sum]
    rw [hmin]
    symm
    have hsub : Finset.range (min k n + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i ≤ n) h
    · intro i hi1 hi2
      rw [Finset.mem_range] at hi1 hi2
      exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : i < min k n + 1) hi2
  have hsum_0 : Summable (H 0) ∧
      (∑' n : ℕ, H 0 n) =
        -((TauCeti.qPochhammer q q k * (1 - a) * (1 - c / b) * b * z) /
            (TauCeti.qPochhammer c q k * (1 - q) * (1 - a * z) * (1 - c * q ^ k))) *
          phi33 (a * q) (c * q / b) (q ^ (k + 1)) (a * z * q) (c * q ^ (k + 1)) (q ^ 2) q
            (q * b * z) := by
    have hshift_eq : ∀ p : ℕ, H 0 (p + 1) =
        -((TauCeti.qPochhammer q q k * (1 - a) * (1 - c / b) * b * z) /
            (TauCeti.qPochhammer c q k * (1 - q) * (1 - a * z) * (1 - c * q ^ k))) *
          QCalculus.basicHypergeomTerm ![a * q, c * q / b, q ^ (k + 1)]
            ![a * z * q, c * q ^ (k + 1), q ^ 2] q (q * b * z) p := fun p ↦ by
      simpa only [H, Nat.zero_le, ↓reduceIte] using jackson_diff_term_i0 hq1 p
    have hb0' : ∀ r' : Fin 3, ∀ m : ℕ,
        (![a * z * q, c * q ^ (k + 1), q ^ 2] : Fin 3 → 𝕜) r' * q ^ m ≠ 1 := fun r' m ↦ by
      fin_cases r'
      · dsimp; rw [mul_assoc, ← pow_succ']; exact haz (m + 1)
      · dsimp; rw [mul_assoc, ← pow_add]; exact hc (k + 1 + m)
      · dsimp; exact qPochhammer_pow_mul_ne_one hq1 (by omega) m
    have hsumm_phi : Summable
        (QCalculus.basicHypergeomTerm ![a * q, c * q / b, q ^ (k + 1)]
          ![a * z * q, c * q ^ (k + 1), q ^ 2] q (q * b * z)) :=
      QCalculus.summable_basicHypergeomTerm_of_le (r := 3) (s := 3) le_rfl _ hq1 hb0' (q * b * z)
    have hsumm_H0 : Summable (H 0) :=
      (summable_nat_add_iff 1).mp
        ((hsumm_phi.mul_left _).congr fun p ↦ (hshift_eq p).symm)
    refine ⟨hsumm_H0, ?_⟩
    have h00 : H 0 0 = 0 := by
      have hk1 : k = (k - 1) + 1 := by omega
      dsimp only [H, G]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Nat.sub_zero,
        show (q ^ 0 : 𝕜) = 1 from pow_zero q, hk1, TauCeti.qPochhammer_one_left_succ]
      simp
    rw [hsumm_H0.tsum_eq_zero_add, h00, zero_add, tsum_congr hshift_eq, tsum_mul_left,
      phi33_def, QCalculus.basicHypergeom_def]
  have hsum_i : ∀ i ∈ Finset.Icc 1 k, Summable (H i) ∧
      (∑' n : ℕ, H i n) =
        (TauCeti.qPochhammer (q ^ i) q (k - i) / TauCeti.qPochhammer c q k) *
          QAnalogue.qBinom q k i * q ^ (2 * i.choose 2) *
          (TauCeti.qPochhammer a q i * TauCeti.qPochhammer c q i /
            (TauCeti.qPochhammer (a * z) q i * TauCeti.qPochhammer (c * q ^ k) q i)) *
          z ^ i *
          phi33 (a * q ^ i) (c * q ^ i / b) (q ^ k) (a * z * q ^ i) (c * q ^ (k + i))
            (q ^ i) q (q ^ i * b * z) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hshift_eq : ∀ m : ℕ, G (m + i) i =
        (TauCeti.qPochhammer (q ^ i) q (k - i) / TauCeti.qPochhammer c q k) *
          QAnalogue.qBinom q k i * q ^ (2 * i.choose 2) *
          (TauCeti.qPochhammer a q i * TauCeti.qPochhammer c q i /
            (TauCeti.qPochhammer (a * z) q i * TauCeti.qPochhammer (c * q ^ k) q i)) *
          z ^ i *
          QCalculus.basicHypergeomTerm ![a * q ^ i, c * q ^ i / b, q ^ k]
            ![a * z * q ^ i, c * q ^ (k + i), q ^ i] q (q ^ i * b * z) m := fun m ↦
      jackson_diff_term_succ hi.1 hi.2 hq1 hb0 m
    have hbi : ∀ r' : Fin 3, ∀ m : ℕ,
        (![a * z * q ^ i, c * q ^ (k + i), q ^ i] : Fin 3 → 𝕜) r' * q ^ m ≠ 1 := fun r' m ↦ by
      fin_cases r'
      · dsimp; rw [mul_assoc, ← pow_add]; exact haz (i + m)
      · dsimp; rw [mul_assoc, ← pow_add]; exact hc (k + i + m)
      · dsimp; exact qPochhammer_pow_mul_ne_one hq1 hi.1 m
    have hsumm_phi : Summable
        (QCalculus.basicHypergeomTerm ![a * q ^ i, c * q ^ i / b, q ^ k]
          ![a * z * q ^ i, c * q ^ (k + i), q ^ i] q (q ^ i * b * z)) :=
      QCalculus.summable_basicHypergeomTerm_of_le (r := 3) (s := 3) le_rfl _ hq1 hbi
        (q ^ i * b * z)
    obtain ⟨hs, hts⟩ := tsum_ite_le_eq_tsum_add i (fun n ↦ G n i)
      ((hsumm_phi.mul_left _).congr fun m ↦ (hshift_eq m).symm)
    refine ⟨hs, ?_⟩
    rw [hts, tsum_congr hshift_eq, tsum_mul_left, phi33_def, QCalculus.basicHypergeom_def]
  have hsum_all : ∀ i ∈ Finset.range (k + 1), Summable (H i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hsum_0.1
    · exact (hsum_i i (Finset.mem_Icc.mpr ⟨hi0, Nat.lt_succ_iff.mp hi⟩)).1
  have hrhs : (qDiffOp q)^[k] g c =
      (TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q) *
        (-((TauCeti.qPochhammer q q k * (1 - a) * (1 - c / b) * b * z) /
            (TauCeti.qPochhammer c q k * (1 - q) * (1 - a * z) * (1 - c * q ^ k))) *
          phi33 (a * q) (c * q / b) (q ^ (k + 1)) (a * z * q) (c * q ^ (k + 1)) (q ^ 2) q
            (q * b * z) +
          ∑ i ∈ Finset.Icc 1 k,
            (TauCeti.qPochhammer (q ^ i) q (k - i) / TauCeti.qPochhammer c q k) *
              QAnalogue.qBinom q k i * q ^ (2 * i.choose 2) *
              (TauCeti.qPochhammer a q i * TauCeti.qPochhammer c q i /
                (TauCeti.qPochhammer (a * z) q i * TauCeti.qPochhammer (c * q ^ k) q i)) *
              z ^ i *
              phi33 (a * q ^ i) (c * q ^ i / b) (q ^ k) (a * z * q ^ i) (c * q ^ (k + i))
                (q ^ i) q (q ^ i * b * z)) := by
    dsimp only [g]
    rw [qDiffOp_iterate_const_mul, hphi22_eq,
      qDiffOp_iterate_tsum q (fun n t ↦ J_term n t) k hc0 hq0 hsum_j,
      tsum_congr hterm_diff, Summable.tsum_finsetSum hsum_all,
      sum_range_succ_eq_zero_add_Icc _ hk, hsum_0.2]
    congr 2
    exact Finset.sum_congr rfl fun i hi ↦ (hsum_i i hi).2
  exact hlhs.symm.trans (hcongr.trans hrhs)

/-- **Repaired Theorem 16** (`main.tex:735-753`): isolated ${}_3\phi_2$ representation obtained
by dividing `qDiffOp_iterate_jackson_eq` by its nonzero prefactor. -/
theorem phi32_eq_jackson_qDiffOp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {a b c q z : 𝕜} {k : ℕ} (hk : 1 ≤ k) (hc0 : c ≠ 0) (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hz : ‖z‖ < 1) (hb0 : b ≠ 0) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hz0 : z ≠ 0)
    (hc : ∀ m : ℕ, c * q ^ m ≠ 1) (haz : ∀ m : ℕ, a * z * q ^ m ≠ 1) :
    QCalculus.phi32 (a * q) (b * q) (q ^ (k + 1)) (c * q ^ (k + 1)) (q ^ 2) q z =
      (TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q) *
        (-(b * (1 - c / b) / ((1 - b) * (1 - a * z))) *
          phi33 (a * q) (c * q / b) (q ^ (k + 1)) (a * z * q) (c * q ^ (k + 1)) (q ^ 2) q
            (q * b * z) +
          ((1 - q) * (1 - c * q ^ k) /
            ((1 - a) * (1 - b) * TauCeti.qPochhammer q q k * z)) *
            ∑ i ∈ Finset.Icc 1 k,
              QAnalogue.qBinom q k i * TauCeti.qPochhammer (q ^ i) q (k - i) *
                q ^ (2 * i.choose 2) *
                (TauCeti.qPochhammer a q i * TauCeti.qPochhammer c q i /
                  (TauCeti.qPochhammer (a * z) q i * TauCeti.qPochhammer (c * q ^ k) q i)) *
                z ^ i *
                phi33 (a * q ^ i) (c * q ^ i / b) (q ^ k) (a * z * q ^ i) (c * q ^ (k + i))
                  (q ^ i) q (q ^ i * b * z)) := by
  have heq := qDiffOp_iterate_jackson_eq hk hc0 hq0 hq1 hz hb0 hc haz
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.symm
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq1
  have h1az : 1 - a * z ≠ 0 := sub_ne_zero.mpr (by simpa using (haz 0).symm)
  have h1ck : 1 - c * q ^ k ≠ 0 := sub_ne_zero.mpr (hc k).symm
  have hqk : TauCeti.qPochhammer q q k ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq1 k
  have hck : TauCeti.qPochhammer c q k ≠ 0 := qPochhammer_ne_zero_of_forall hc k
  have hck1 : TauCeti.qPochhammer c q (k + 1) ≠ 0 := qPochhammer_ne_zero_of_forall hc (k + 1)
  let P : 𝕜 := (1 - a) * (1 - b) * TauCeti.qPochhammer q q k * z /
    (TauCeti.qPochhammer c q (k + 1) * (1 - q))
  have hP : P ≠ 0 := by
    dsimp only [P]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1a h1b) hqk) hz0)
      (mul_ne_zero hck1 h1q)
  have hisol : QCalculus.phi32 (a * q) (b * q) (q ^ (k + 1)) (c * q ^ (k + 1)) (q ^ 2) q z =
      (TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q) *
        (P⁻¹ * (-((TauCeti.qPochhammer q q k * (1 - a) * (1 - c / b) * b * z) /
            (TauCeti.qPochhammer c q k * (1 - q) * (1 - a * z) * (1 - c * q ^ k))) *
          phi33 (a * q) (c * q / b) (q ^ (k + 1)) (a * z * q) (c * q ^ (k + 1)) (q ^ 2) q
            (q * b * z)) +
          P⁻¹ * ∑ i ∈ Finset.Icc 1 k,
            (TauCeti.qPochhammer (q ^ i) q (k - i) / TauCeti.qPochhammer c q k) *
              QAnalogue.qBinom q k i * q ^ (2 * i.choose 2) *
              (TauCeti.qPochhammer a q i * TauCeti.qPochhammer c q i /
                (TauCeti.qPochhammer (a * z) q i * TauCeti.qPochhammer (c * q ^ k) q i)) *
              z ^ i *
              phi33 (a * q ^ i) (c * q ^ i / b) (q ^ k) (a * z * q ^ i) (c * q ^ (k + i))
                (q ^ i) q (q ^ i * b * z)) := by
    have hmul := congrArg (P⁻¹ * ·) heq
    rw [← mul_assoc, inv_mul_cancel₀ hP, one_mul] at hmul
    rw [hmul, mul_left_comm P⁻¹, mul_add]
  have h0 : P⁻¹ * (-((TauCeti.qPochhammer q q k * (1 - a) * (1 - c / b) * b * z) /
        (TauCeti.qPochhammer c q k * (1 - q) * (1 - a * z) * (1 - c * q ^ k))) *
        phi33 (a * q) (c * q / b) (q ^ (k + 1)) (a * z * q) (c * q ^ (k + 1)) (q ^ 2) q
          (q * b * z)) =
      -(b * (1 - c / b) / ((1 - b) * (1 - a * z))) *
        phi33 (a * q) (c * q / b) (q ^ (k + 1)) (a * z * q) (c * q ^ (k + 1)) (q ^ 2) q
          (q * b * z) := by
    dsimp only [P]
    rw [inv_div, TauCeti.qPochhammer_succ c q k]
    field_simp [h1a, h1b, h1q, h1az, h1ck, hqk, hck, hz0]
  have h1 : (P⁻¹ * ∑ i ∈ Finset.Icc 1 k,
        (TauCeti.qPochhammer (q ^ i) q (k - i) / TauCeti.qPochhammer c q k) *
          QAnalogue.qBinom q k i * q ^ (2 * i.choose 2) *
          (TauCeti.qPochhammer a q i * TauCeti.qPochhammer c q i /
            (TauCeti.qPochhammer (a * z) q i * TauCeti.qPochhammer (c * q ^ k) q i)) *
          z ^ i *
          phi33 (a * q ^ i) (c * q ^ i / b) (q ^ k) (a * z * q ^ i) (c * q ^ (k + i))
            (q ^ i) q (q ^ i * b * z)) =
      ((1 - q) * (1 - c * q ^ k) /
          ((1 - a) * (1 - b) * TauCeti.qPochhammer q q k * z)) *
        ∑ i ∈ Finset.Icc 1 k,
          QAnalogue.qBinom q k i * TauCeti.qPochhammer (q ^ i) q (k - i) *
            q ^ (2 * i.choose 2) *
            (TauCeti.qPochhammer a q i * TauCeti.qPochhammer c q i /
              (TauCeti.qPochhammer (a * z) q i * TauCeti.qPochhammer (c * q ^ k) q i)) *
            z ^ i *
            phi33 (a * q ^ i) (c * q ^ i / b) (q ^ k) (a * z * q ^ i) (c * q ^ (k + i))
              (q ^ i) q (q ^ i * b * z) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [P]
    rw [inv_div, TauCeti.qPochhammer_succ c q k]
    field_simp [h1a, h1b, h1q, h1ck, hqk, hck, hz0]
  rw [hisol, h0, h1]

end JacksonTransform

end Papers.arxiv_2502_20109
