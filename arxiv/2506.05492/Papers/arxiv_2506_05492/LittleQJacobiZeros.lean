module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Martínez-Finkelshtein, Rafael
   Morales, Daniel Perales, "Zeros of orthogonal little 𝑞-Jacobi polynomials: Interlacing and
   monotonicity", arXiv:2506.05492, https://arxiv.org/abs/2506.05492, DOI:
   https://doi.org/10.1090/proc/17603. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05492.LimitStability
public import Papers.arxiv_2506_05492.InterlacingTools
public import PaperLib.Analysis.OrthogonalPolynomials.MarkovMonotonicity
public import PaperLib.Analysis.QCalculus.LittleQJacobi

/-!
# Zeros of Little $q$-Jacobi and $q$-Bessel Polynomials

Formalization of Section 2.2 (Eqs. (14)--(16)), Section 3.1 (Theorem A, Theorem 3.1, Theorem 3.2,
Corollary 3.3, Proposition 3.4, Proposition 3.5, and Theorem 3.6), and Section 4 (Proposition 4.2
and all proofs) of Martínez-Finkelshtein, Morales, and Perales (`arXiv:2506.05492`):

1. **Discrete orthogonality and consecutive interlacing (Section 2.2, Eqs. (14)--(15))**:
   moment summability (`hasDiscreteMoments_littleQJacobi`), localization of all simple zeros in
   $(0, 1)$ (`littleQJacobiPoly_hasAllRootsIn_Ioo`, `littleQJacobiPoly_roots_nodup`), and
   consecutive interlacing $p_{n+1} \prec p_n$ (`littleQJacobiPoly_strictInterlaces_pred`).
2. **Contiguous relations (Section 4, Proposition 4.2, Eqs. (40)--(43))**:
   `prop_4_2_contiguous1` through `prop_4_2_contiguous4`.
3. **Monotonicity of zeros (Theorem 3.1)**: strict increase in $b$ (`thm_3_1_strictRootLt_b`,
   `thm_3_1_rootLe_b`) and strict decrease in $a$ (`thm_3_1_strictRootLt_a`, `thm_3_1_rootLe_a`).
4. **Interlacing and logarithmic mesh (Theorem A and Theorem 3.2)**: Eqs. (23)--(25)
   (`thm_A_interlacing1`, `thm_A_interlacing2`, `thm_A_interlacing3`), logarithmic mesh
   membership $p_n(\cdot; a, b) \in \mathbb{P}_n^q((0, 1))$ (`thm_3_2_inLogMeshClass`,
   `thm_3_2_inLogMeshClass_Ioi`), and parts (i)--(iii) (`thm_3_2_i`, `thm_3_2_ii`, `thm_3_2_iii`).
5. **Continuous parameter interlacing (Corollary 3.3)**: weak versions (`cor_3_3_i_weak`,
   `cor_3_3_ii_weak`) and sharp strict versions (`cor_3_3_i`, `cor_3_3_ii`).
6. **Non-orthogonal factorizations (Propositions 3.4 and 3.5, Eqs. (26)--(28))**: the factor $E_k$
   (`littleQJacobiFactorE`), the factorization at $b = q^{-k}$ (`prop_3_4_factorization`) and its
   sharp closed logarithmic-mesh localization in $(0, 1]$ (`prop_3_4_inClosedLogMeshClass`), and
   the normalized factorization at $a = q^{-k}$ (`prop_3_5_normalized`).
7. **Zeros of $q$-Bessel polynomials (Theorem 3.6, Eqs. (29)--(30))**: sharp logarithmic-mesh
   localization $B_n(\cdot; b \mid q) \in \mathbb{P}_n^q((0, 1))$
   (`thm_3_6_qBessel_inLogMeshClass`) and weak interlacing
   $B_n(\cdot; b \mid q) \preccurlyeq B_n(\cdot; t b \mid q)$ (`thm_3_6_qBessel_weakInterlaces`).

Source: `little_q-jacobi.tex`, Sections 2.2, 3.1, and 4.
-/

@[expose] public section

open Filter Topology
open scoped Polynomial

namespace Papers.arxiv_2506_05492

/-! ### Private real-order, sign-alternation, and $q$-Pochhammer helpers -/

section Helpers

private lemma mul_pow_lt_one {x q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hx : x < 1) (m : ℕ) :
    x * q ^ m < 1 := by
  rcases le_or_gt x 0 with hx0 | hx0
  · exact (mul_nonpos_of_nonpos_of_nonneg hx0 (pow_nonneg hq₀.le m)).trans_lt zero_lt_one
  · exact (mul_le_of_le_one_right hx0.le (pow_le_one₀ hq₀.le hq₁.le)).trans_lt hx

private lemma mul_q_lt_one {x q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hx : x * q < 1) :
    q * x * q < 1 := by
  rw [show q * x * q = (x * q) * q ^ 1 by ring]; exact mul_pow_lt_one hq₀ hq₁ hx 1

private lemma mul_q2_lt_one {x q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hx : x * q < 1) :
    q ^ 2 * x * q < 1 := by
  rw [show q ^ 2 * x * q = (x * q) * q ^ 2 by ring]; exact mul_pow_lt_one hq₀ hq₁ hx 2

private lemma ab_pow_lt_one {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (ha₀ : 0 < a)
    (ha₁ : a * q < 1) (hb₁ : b * q < 1) (m : ℕ) : a * b * q ^ (m + 2) < 1 := by
  rw [show a * b * q ^ (m + 2) = (a * q) * ((b * q) * q ^ m) by rw [pow_add, sq]; ring]
  have haq₀ := mul_pos ha₀ hq₀
  have h2 := mul_pow_lt_one hq₀ hq₁ hb₁ m
  rcases le_or_gt ((b * q) * q ^ m) 0 with hle | hpos
  · exact (mul_nonpos_of_nonneg_of_nonpos haq₀.le hle).trans_lt zero_lt_one
  · exact (mul_lt_mul_of_pos_left h2 haq₀).trans (by linarith)

private lemma one_sub_b_pow_mul_pos {b q z : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hb₁ : b * q < 1)
    (hz₀ : 0 < z) (hz₁ : z < 1) (m : ℕ) : 0 < 1 - b * q ^ (m + 1) * z := by
  have hbq : b * q ^ (m + 1) < 1 := by
    rw [pow_succ', ← mul_assoc, mul_comm b q, mul_comm q b]; exact mul_pow_lt_one hq₀ hq₁ hb₁ m
  rcases le_or_gt (b * q ^ (m + 1)) 0 with hle | hpos
  · linarith [mul_nonpos_of_nonpos_of_nonneg hle hz₀.le]
  · linarith [(mul_lt_of_lt_one_right hpos hz₁).trans hbq]

private lemma mul_lt_one_of_lt_inv {a q : ℝ} (hq₀ : 0 < q) (ha : a < q⁻¹) : a * q < 1 := by
  have h := mul_lt_mul_of_pos_right ha hq₀; rwa [inv_mul_cancel₀ hq₀.ne'] at h

private lemma strictInterlaces_one_one : StrictInterlaces (1 : ℝ[X]) 1 :=
  ⟨one_ne_zero, one_ne_zero, Polynomial.Splits.one, Polynomial.Splits.one, Or.inl rfl,
    fun _ hk _ ↦ by
      rw [length_sortedRootsAsc_of_splits Polynomial.Splits.one, Polynomial.natDegree_one] at hk
      omega,
    fun _ hk _ ↦ by
      rw [length_sortedRootsAsc_of_splits Polynomial.Splits.one, Polynomial.natDegree_one] at hk
      omega⟩

private lemma weakInterlaces_refl {p : ℝ[X]} (hp0 : p ≠ 0) (hp : p.Splits) :
    WeakInterlaces p p :=
  ⟨hp0, hp0, hp, hp, Or.inl rfl, fun _ _ _ ↦ le_rfl,
    fun k hk hk1 ↦ sortedRootsAsc_monotone hk hk1 (Nat.le_succ k)⟩

private lemma eval_right_ne_zero_of_strictInterlaces {p r : ℝ[X]} {m : ℕ}
    (hp_deg : p.natDegree = m + 1) (hr_deg : r.natDegree = m)
    (hpr : StrictInterlaces p r) {z : ℝ} (hz : z ∈ p.roots) : r.eval z ≠ 0 := by
  intro hrz
  rcases List.getElem_of_mem (mem_sortedRootsAsc.mpr hz) with ⟨i, hi, rfl⟩
  rcases List.getElem_of_mem (mem_sortedRootsAsc.mpr
    ((Polynomial.mem_roots hpr.ne_zero_right).mpr hrz)) with ⟨j, hj, heq⟩
  have hlp : (sortedRootsAsc p).length = m + 1 := by
    rw [length_sortedRootsAsc_of_splits hpr.splits_left, hp_deg]
  have hlr : (sortedRootsAsc r).length = m := by
    rw [length_sortedRootsAsc_of_splits hpr.splits_right, hr_deg]
  rcases lt_or_ge j i with hji | hij
  · linarith [hpr.2.2.2.2.2.2 j hj (by omega),
      sortedRootsAsc_monotone (p := p) (by omega) hi (by omega : j + 1 ≤ i)]
  · linarith [hpr.2.2.2.2.2.1 i hi (by omega), sortedRootsAsc_monotone (p := r) (by omega) hj hij]

private lemma isCoprime_of_splits_no_common_root {f g : ℝ[X]} (hg0 : g ≠ 0)
    (hg_sp : g.Splits) (hno : ∀ z : ℝ, g.eval z = 0 → f.eval z ≠ 0) : IsCoprime f g := by
  rw [hg_sp.eq_prod_roots]
  refine IsCoprime.mul_right ⟨0, Polynomial.C g.leadingCoeff⁻¹, by
    rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr
      hg0), Polynomial.C_1]⟩ ?_
  have haux : ∀ s : Multiset ℝ, (∀ r ∈ s, f.eval r ≠ 0) →
      IsCoprime f (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod := fun s ↦
    Multiset.induction_on s (fun _ ↦ by simpa using isCoprime_one_right) fun r s ih h ↦ by
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact IsCoprime.mul_right ((Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd.mpr
        fun hdvd ↦ h r (Multiset.mem_cons_self r s) (Polynomial.dvd_iff_isRoot.mp hdvd)).symm
        (ih fun t ht ↦ h t (Multiset.mem_cons_of_mem ht))
  exact haux g.roots fun r hr ↦ hno r ((Polynomial.mem_roots hg0).mp hr)

private lemma eval_eq_leadingCoeff_mul_fin_prod {p : ℝ[X]} {n : ℕ} (hp : p.Splits)
    (hdeg : p.natDegree = n) (x : ℝ) :
    p.eval x = p.leadingCoeff * ∏ i : Fin n, (x - (sortedRootsAsc p)[i.val]'(by
      rw [length_sortedRootsAsc_of_splits hp, hdeg]; exact i.isLt)) := by
  have hlen : (sortedRootsAsc p).length = n := by rw [length_sortedRootsAsc_of_splits hp, hdeg]
  have h1 := hp.eval_eq_prod_roots x
  rw [← coe_sortedRootsAsc, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_getElem] at h1
  rw [h1]; congr 1
  exact Finset.prod_equiv (finCongr (by simp [hlen])) (fun _ ↦ by simp) fun i _ ↦ by simp

private lemma card_filter_fin_ge (m j : ℕ) :
    (Finset.univ.filter fun i : Fin m ↦ j ≤ i.val).card = m - j := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective,
    show (Finset.univ.filter fun i : Fin m ↦ j ≤ i.val).image Fin.val = Finset.Ico j m by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      exact ⟨fun ⟨i, hi, hx⟩ ↦ hx ▸ ⟨hi, i.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩,
    Nat.card_Ico]

private lemma brandenInterlaces_of_eval_sign_at_roots {P R G : ℝ[X]} {m d : ℕ}
    (hP_deg : P.natDegree = m + 1) (hR_deg : R.natDegree = m) (hG_deg : G.natDegree = d)
    (hd : d = m ∨ d = m + 1)
    (hP_lc : 0 < (-1 : ℝ) ^ (m + 1) * P.leadingCoeff)
    (hR_lc : 0 < (-1 : ℝ) ^ m * R.leadingCoeff)
    (hG_lc : 0 < (-1 : ℝ) ^ d * G.leadingCoeff)
    (hPR : StrictInterlaces P R)
    (hsign : ∀ z ∈ P.roots, 0 < ((-1 : ℝ) ^ d * G.eval z) * ((-1 : ℝ) ^ m * R.eval z)) :
    (Polynomial.C ((-1 : ℝ) ^ d) * G).BrandenInterlaces (Polynomial.C ((-1 : ℝ) ^ (m + 1)) * P) ∧
      IsCoprime (Polynomial.C ((-1 : ℝ) ^ d) * G) (Polynomial.C ((-1 : ℝ) ^ (m + 1)) * P) ∧
      (Polynomial.C ((-1 : ℝ) ^ d) * G) ≠ 0 := by
  have hsm : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hsm1 : (-1 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (by norm_num)
  have hsd : (-1 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  set P' := Polynomial.C ((-1 : ℝ) ^ (m + 1)) * P
  set R' := Polynomial.C ((-1 : ℝ) ^ m) * R
  set G' := Polynomial.C ((-1 : ℝ) ^ d) * G
  have hP'_lead : 0 < P'.leadingCoeff := by
    rwa [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  have hR'_lead : 0 < R'.leadingCoeff := by
    rwa [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  have hG'_lead : 0 < G'.leadingCoeff := by
    rwa [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  have hP'_deg : P'.natDegree = m + 1 := by rw [Polynomial.natDegree_C_mul hsm1, hP_deg]
  have hR'_deg : R'.natDegree = m := by rw [Polynomial.natDegree_C_mul hsm, hR_deg]
  have hG'_deg : G'.natDegree = d := by rw [Polynomial.natDegree_C_mul hsd, hG_deg]
  have hPR' : StrictInterlaces P' R' := (hPR.C_mul_left hsm1).C_mul_right hsm
  have hlp : (sortedRootsAsc P').length = m + 1 := by
    rw [length_sortedRootsAsc_of_splits hPR'.splits_left, hP'_deg]
  have hlr : (sortedRootsAsc R').length = m := by
    rw [length_sortedRootsAsc_of_splits hPR'.splits_right, hR'_deg]
  have hdp_len : P'.sortedRootsDesc.length = m + 1 := by
    rw [Polynomial.length_sortedRootsDesc_of_splits hPR'.splits_left, hP'_deg]
  have hsign_R : ∀ (k : ℕ) (hk : k < P'.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ k * R'.eval P'.sortedRootsDesc[k] := by
    intro k hk
    rw [sortedRootsDesc_getElem_eq_sortedRootsAsc P' hk]
    set j := (sortedRootsAsc P').length - 1 - k
    set z₀ := (sortedRootsAsc P')[j]'(by omega)
    rw [eval_eq_leadingCoeff_mul_fin_prod hPR'.splits_right hR'_deg z₀,
      show (-1 : ℝ) ^ k * (R'.leadingCoeff *
          ∏ i : Fin m, (z₀ - (sortedRootsAsc R')[i.val]'(by omega))) =
        R'.leadingCoeff * ∏ i : Fin m,
          ((if j ≤ i.val then (-1 : ℝ) else 1) * (z₀ - (sortedRootsAsc R')[i.val]'(by omega))) by
        rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.prod_const, card_filter_fin_ge m j, show m - j = k by omega]; ring]
    refine mul_pos hR'_lead (Finset.prod_pos fun i _ ↦ ?_)
    split_ifs with hij
    · linarith [hPR'.2.2.2.2.2.1 j (by omega) (by omega),
        sortedRootsAsc_monotone (p := R') (by omega) (by omega) hij]
    · push Not at hij
      have hjm1 : j - 1 + 1 = j := by omega
      have hlt : (sortedRootsAsc R')[j - 1]'(by omega) < z₀ := by
        simpa only [hjm1] using hPR'.2.2.2.2.2.2 (j - 1) (by omega) (by omega)
      linarith [sortedRootsAsc_monotone (p := R') (by omega) (by omega) (by omega : i.val ≤ j - 1)]
  have hsign_G : ∀ (k : ℕ) (hk : k < P'.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ k * G'.eval P'.sortedRootsDesc[k] := by
    intro k hk
    set z := P'.sortedRootsDesc[k]
    have hz_mem : z ∈ P.roots := by
      have := Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk)
      rwa [Polynomial.roots_C_mul P hsm1] at this
    have hprod_pos : 0 < ((-1 : ℝ) ^ k * G'.eval z) * ((-1 : ℝ) ^ k * R'.eval z) := by
      have hsqk : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have halg : ((-1 : ℝ) ^ k * G'.eval z) * ((-1 : ℝ) ^ k * R'.eval z) =
          ((-1 : ℝ) ^ k) ^ 2 * (((-1 : ℝ) ^ d * G.eval z) * ((-1 : ℝ) ^ m * R.eval z)) := by
        simp only [G', R', Polynomial.eval_mul, Polynomial.eval_C]; ring
      rw [halg, hsqk, one_mul]; exact hsign z hz_mem
    exact pos_of_mul_pos_left hprod_pos (hsign_R k hk).le
  obtain ⟨hG'_pos, hbr⟩ := Polynomial.brandenInterlaces_of_eval_sortedRootsDesc_sign
    ⟨hPR'.splits_left, hP'_lead⟩ hPR'.nodup_left hG'_lead (by omega) hsign_G
  have hcop : IsCoprime G' P' := by
    refine isCoprime_of_splits_no_common_root hPR'.ne_zero_left hPR'.splits_left fun z hzp hzg ↦ ?_
    rcases List.getElem_of_mem (Polynomial.mem_sortedRootsDesc.mpr
      ((Polynomial.mem_roots hPR'.ne_zero_left).mpr hzp)) with ⟨k, hk, rfl⟩
    have hpos := hsign_G k hk; rw [hzg, mul_zero] at hpos; exact lt_irrefl 0 hpos
  exact ⟨hbr, hcop, hG'_pos.ne_zero⟩

private lemma neg_one_pow_mul_cancel (k : ℕ) (f : ℝ[X]) :
    Polynomial.C ((-1 : ℝ) ^ k) * (Polynomial.C ((-1 : ℝ) ^ k) * f) = f := by
  rw [← mul_assoc, ← Polynomial.C_mul, ← sq, ← pow_mul, mul_comm k 2, pow_mul]; norm_num

private lemma strictInterlaces_succ_of_same_sign_at_roots {p r g : ℝ[X]} {n : ℕ}
    (hp_deg : p.natDegree = n + 1) (hr_deg : r.natDegree = n) (hg_deg : g.natDegree = n)
    (hp_lc : 0 < (-1 : ℝ) ^ (n + 1) * p.leadingCoeff)
    (hr_lc : 0 < (-1 : ℝ) ^ n * r.leadingCoeff)
    (hg_lc : 0 < (-1 : ℝ) ^ n * g.leadingCoeff)
    (hpr : StrictInterlaces p r) (hsign : ∀ z ∈ p.roots, 0 < g.eval z * r.eval z) :
    StrictInterlaces p g := by
  have hsn : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hsn1 : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (by norm_num)
  obtain ⟨hbr, hcop, hg'0⟩ := brandenInterlaces_of_eval_sign_at_roots hp_deg hr_deg hg_deg
    (Or.inl rfl) hp_lc hr_lc hg_lc hpr fun z hz ↦ by
      have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have halg : ((-1 : ℝ) ^ n * g.eval z) * ((-1 : ℝ) ^ n * r.eval z) =
          ((-1 : ℝ) ^ n) ^ 2 * (g.eval z * r.eval z) := by ring
      rw [halg, hsq, one_mul]; exact hsign z hz
  have hint' := strictInterlaces_of_brandenInterlaces_succ
    (mul_ne_zero (Polynomial.C_ne_zero.mpr hsn1) hpr.ne_zero_left) hg'0 hbr
    (by rw [Polynomial.natDegree_C_mul hsn, Polynomial.natDegree_C_mul hsn1, hg_deg, hp_deg]) hcop
  have hres := (hint'.C_mul_left hsn1).C_mul_right hsn
  rwa [neg_one_pow_mul_cancel, neg_one_pow_mul_cancel] at hres

/-- Equal-degree strict interlacing sandwich: if $\alpha \ll P \ll_{\mathrm{strict}} R \ll \beta$
and $\alpha \prec \beta$ with equal degrees, then $P \prec R$. -/
lemma strictInterlaces_of_sandwich {α P R β : ℝ[X]}
    (hαP : RootLe α P) (hPR : StrictRootLt P R) (hRβ : RootLe R β)
    (hαβ : StrictInterlaces α β) (hdeg : β.natDegree = α.natDegree) :
    StrictInterlaces P R := by
  refine ⟨hPR.1, hPR.2.1, hPR.2.2.1, hPR.2.2.2.1, Or.inl hPR.2.2.2.2.1.symm, hPR.2.2.2.2.2,
    fun k hkr hkp ↦ ?_⟩
  have := length_sortedRootsAsc_of_splits hαP.2.2.1
  have := length_sortedRootsAsc_of_splits hPR.2.2.1
  have := length_sortedRootsAsc_of_splits hPR.2.2.2.1
  have := length_sortedRootsAsc_of_splits hRβ.2.2.2.1
  have := hαP.2.2.2.2.1; have := hPR.2.2.2.2.1; have := hRβ.2.2.2.2.1
  exact lt_of_le_of_lt (hRβ.2.2.2.2.2 k hkr (by omega))
    (lt_of_lt_of_le (hαβ.2.2.2.2.2.2 k (by omega) (by omega))
      (hαP.2.2.2.2.2 (k + 1) (by omega) hkp))

private lemma qPochhammer_ne_zero_of_le {K : Type*} [Field K] {a q : K} {m n : ℕ}
    (hmn : m ≤ n) (hn : TauCeti.qPochhammer a q n ≠ 0) : TauCeti.qPochhammer a q m ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff] at hn ⊢; exact fun k hk ↦ hn k (lt_of_lt_of_le hk hmn)

private lemma qPochhammer_inv_pow_mul_self {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {n k : ℕ} (hkn : k ≤ n) :
    TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer q q (n - k) =
      (-1 : K) ^ k * q ^ ((k.choose 2 : ℤ) - (n * k : ℤ)) * TauCeti.qPochhammer q q n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : TauCeti.qPochhammer q q (n - k) =
        TauCeti.qPochhammer q q (n - (k + 1)) * (1 - q ^ (n - k)) := by
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      conv_lhs => rw [hsub, TauCeti.qPochhammer_succ, ← pow_succ']
      rw [← hsub]
    have hfac : 1 - (q ^ n)⁻¹ * q ^ k = -q ^ ((k : ℤ) - n) * (1 - q ^ (n - k)) := by
      rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast, div_eq_mul_inv,
        show q ^ n = q ^ (n - k) * q ^ k by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
      field_simp [pow_ne_zero (n - k) hq, pow_ne_zero k hq]; ring
    have hch : ((k + 1).choose 2 : ℤ) = (k.choose 2 : ℤ) + k := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, Nat.cast_add, add_comm]
    calc
      TauCeti.qPochhammer ((q ^ n)⁻¹) q (k + 1) * TauCeti.qPochhammer q q (n - (k + 1))
          = -q ^ ((k : ℤ) - n) * (TauCeti.qPochhammer ((q ^ n)⁻¹) q k *
              TauCeti.qPochhammer q q (n - k)) := by
            rw [TauCeti.qPochhammer_succ, hfac, hstep]; ring
      _ = (-1 : K) ^ (k + 1) *
            (q ^ ((k : ℤ) - n) * q ^ ((k.choose 2 : ℤ) - (n * k : ℤ))) *
            TauCeti.qPochhammer q q n := by rw [ih (by omega), pow_succ']; ring
      _ = (-1 : K) ^ (k + 1) * q ^ (((k + 1).choose 2 : ℤ) - (n * (k + 1) : ℤ)) *
            TauCeti.qPochhammer q q n := by
            rw [← zpow_add₀ hq, hch]; congr 3; ring

private lemma contiguous1_coeff_pos {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₁ : b * q < 1) (m : ℕ) :
    0 < a * (1 - q ^ (m + 1)) * (1 - a * b * q ^ (m + 4)) /
      (q ^ ((m : ℤ) - 1) * (1 - a * q) * (1 - a * q ^ 2)) := by
  have haq2 : 0 < 1 - a * q ^ 2 := by
    rw [show a * q ^ 2 = (a * q) * q ^ 1 by ring]
    exact sub_pos.mpr (mul_pow_lt_one hq₀ hq₁ ha₁ 1)
  exact div_pos (mul_pos (mul_pos ha₀ (sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero m))))
    (sub_pos.mpr (ab_pow_lt_one hq₀ hq₁ ha₀ ha₁ hb₁ (m + 2))))
    (mul_pos (mul_pos (zpow_pos hq₀ _) (sub_pos.mpr ha₁)) haq2)

end Helpers

/-! ### Discrete orthogonality, roots in $(0, 1)$, and consecutive interlacing (Section 2.2) -/

section OrthogonalityZeros

/-- Moment summability for the little $q$-Jacobi discrete orthogonality measure on
$\{q^k : k \in \mathbb{N}\}$ (`Eq. (15)`). -/
theorem hasDiscreteMoments_littleQJacobi {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₁ : b * q < 1) :
    Polynomial.HasDiscreteMoments (fun k : ℕ ↦ q ^ k) (QCalculus.littleQJacobiWeight a b q) :=
  ⟨fun k ↦ QCalculus.littleQJacobiWeight_pos hq₀ hq₁ (mul_pos ha₀ hq₀) hb₁ k,
   fun m ↦ QCalculus.summable_littleQJacobiWeight_mul_pow hq₀ hq₁ (mul_pos ha₀ hq₀) ha₁ hb₁ m⟩

/-- Discrete orthogonality of `littleQJacobiPoly n a b q` against lower-degree polynomials. -/
lemma discretePolyFunctional_littleQJacobi_orthog {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₁ : b * q < 1) (n : ℕ) (Q : ℝ[X]) (hQ : Q.degree < n) :
    Polynomial.discretePolyFunctional (fun k : ℕ ↦ q ^ k) (QCalculus.littleQJacobiWeight a b q)
      (hasDiscreteMoments_littleQJacobi hq₀ hq₁ ha₀ ha₁ hb₁)
      (QCalculus.littleQJacobiPoly n a b q * Q) = 0 := by
  rw [Polynomial.discretePolyFunctional_apply]
  exact QCalculus.tsum_littleQJacobiWeight_mul_eval_poly_eq_zero hq₀ hq₁ (mul_pos ha₀ hq₀)
    ha₁ hb₁ hQ

/-- **Section 2.2**: for $0 < q < 1$, $0 < a$, $a q < 1$, and $b q < 1$, the little $q$-Jacobi
polynomial $p_n(x; a, b \mid q)$ splits over `ℝ` of degree `n` with all roots in $(0, 1)$. -/
theorem littleQJacobiPoly_hasAllRootsIn_Ioo {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₁ : b * q < 1) (n : ℕ) :
    HasAllRootsIn (Set.Ioo 0 1) n (QCalculus.littleQJacobiPoly n a b q) := by
  have hx := (pow_right_strictAnti₀ hq₀ hq₁).injective
  have hdm := hasDiscreteMoments_littleQJacobi hq₀ hq₁ ha₀ ha₁ hb₁
  have hdeg := QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ (mul_pos ha₀ hq₀) ha₁ hb₁ n
  have horth := discretePolyFunctional_littleQJacobi_orthog hq₀ hq₁ ha₀ ha₁ hb₁ n
  refine ⟨QCalculus.littleQJacobiPoly_ne_zero n a b q,
    (Polynomial.splits_and_nodup_of_discrete_orthogonal hx hdm hdeg horth).1, hdeg, fun r hr ↦ ?_⟩
  exact Polynomial.roots_mem_Ioo_of_discrete_orthogonal hx hdm
    (fun k ↦ ⟨(pow_pos hq₀ k).le, pow_le_one₀ hq₀.le hq₁.le⟩) hdeg horth hr

/-- All roots of the orthogonal little $q$-Jacobi polynomial $p_n(x; a, b \mid q)$ are simple. -/
theorem littleQJacobiPoly_roots_nodup {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₁ : b * q < 1) (n : ℕ) :
    (QCalculus.littleQJacobiPoly n a b q).roots.Nodup :=
  (Polynomial.splits_and_nodup_of_discrete_orthogonal (pow_right_strictAnti₀ hq₀ hq₁).injective
    (hasDiscreteMoments_littleQJacobi hq₀ hq₁ ha₀ ha₁ hb₁)
    (QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ (mul_pos ha₀ hq₀) ha₁ hb₁ n)
    (discretePolyFunctional_littleQJacobi_orthog hq₀ hq₁ ha₀ ha₁ hb₁ n)).2

/-- Consecutive degree interlacing $p_{n+1}(x; a, b \mid q) \prec p_n(x; a, b \mid q)$ from
discrete orthogonality. -/
theorem littleQJacobiPoly_strictInterlaces_pred {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₁ : b * q < 1) (n : ℕ) :
    StrictInterlaces (QCalculus.littleQJacobiPoly (n + 1) a b q)
      (QCalculus.littleQJacobiPoly n a b q) := by
  have hdm := hasDiscreteMoments_littleQJacobi hq₀ hq₁ ha₀ ha₁ hb₁
  have hdeg := QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ (mul_pos ha₀ hq₀) ha₁ hb₁
  obtain ⟨_, hb, hint⟩ := Polynomial.discrete_orthogonal_roots_interlace
    (pow_right_strictAnti₀ hq₀ hq₁).injective hdm (fun m ↦ QCalculus.littleQJacobiPoly m a b q)
    (QCalculus.littleQJacobiPoly_ne_zero 0 a b q) hdeg (fun m k hmk ↦ by
      rw [Polynomial.discretePolyFunctional_apply]
      simpa [Polynomial.eval_mul, mul_assoc] using
        QCalculus.tsum_littleQJacobiWeight_mul_eval_eq_zero hq₀ hq₁ (mul_pos ha₀ hq₀) ha₁ hb₁ hmk)
    n
  have hp1 := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₀ ha₁ hb₁ (n + 1)
  have hp0 := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₀ ha₁ hb₁ n
  exact ⟨hp1.ne_zero, hp0.ne_zero, hp1.splits, hp0.splits, Or.inr (by rw [hdeg, hdeg]),
    fun k _ hkr ↦ (hint k (by rw [← hb]; exact hkr)).1,
    fun k hkr _ ↦ (hint k (by rw [← hb]; exact hkr)).2⟩

end OrthogonalityZeros

/-! ### Contiguous relations (Section 4, Proposition 4.2) -/

section Proposition42

/-- **Proposition 4.2, Eq. (40) (`contiguousrelation1`)**: first contiguous relation for little
$q$-Jacobi polynomials over a field `K`. -/
theorem prop_4_2_contiguous1 {K : Type*} [Field K] {q a : K} (hq : q ≠ 0) {n : ℕ}
    (haq : TauCeti.qPochhammer (a * q) q (n + 2) ≠ 0)
    (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) (b : K) :
    -QCalculus.littleQJacobiPoly (n + 1) a (q ^ 2 * b) q =
      Polynomial.C (a * (1 - q ^ (n + 1)) * (1 - a * b * q ^ (n + 4)) /
          (q ^ ((n : ℤ) - 1) * (1 - a * q) * (1 - a * q ^ 2))) *
        Polynomial.X * QCalculus.littleQJacobiPoly n (q ^ 2 * a) (q ^ 2 * b) q -
      QCalculus.littleQJacobiPoly (n + 1) (q * a) (q * b) q :=
  QCalculus.littleQJacobiPoly_contiguous1 hq haq hqn b

/-- **Proposition 4.2, Eq. (41) (`contiguousrelation2`)**: second contiguous relation for little
$q$-Jacobi polynomials over a field `K`. -/
theorem prop_4_2_contiguous2 {K : Type*} [Field K] {q a : K} (hq : q ≠ 0) {n : ℕ}
    (haq : TauCeti.qPochhammer (a * q) q (n + 2) ≠ 0)
    (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) (b : K) :
    Polynomial.C ((1 - a * q) * (1 + b * q ^ (n + 1) * (a * q ^ (n + 2) - a * q - 1))) *
        QCalculus.littleQJacobiPoly (n + 1) a b q =
      Polynomial.C ((1 - b * q ^ (n + 1)) * (1 - a * q ^ (n + 2))) *
        QCalculus.littleQJacobiPoly (n + 1) (q * a) (b / q) q +
      Polynomial.C (a * q * (1 - q ^ (n + 1)) * (1 - a * b * q ^ (n + 2))) *
        (Polynomial.C (b * q) * Polynomial.X - 1) *
        QCalculus.littleQJacobiPoly n (q * a) (q * b) q :=
  QCalculus.littleQJacobiPoly_contiguous2 hq haq hqn b

/-- **Proposition 4.2, Eq. (42) (`contiguousrelation3`)**: third contiguous relation for little
$q$-Jacobi polynomials over a field `K`. -/
theorem prop_4_2_contiguous3 {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n : ℕ) (a b : K) :
    Polynomial.C (q ^ (n + 1) * (1 - a * b * q ^ (n + 1))) *
        QCalculus.littleQJacobiPoly (n + 1) a b q =
      Polynomial.C (1 - a * b * q ^ (2 * (n + 1))) *
        (QCalculus.littleQJacobiPoly (n + 1) a (b / q) q).comp (Polynomial.C q * Polynomial.X) -
      Polynomial.C (1 - q ^ (n + 1)) * QCalculus.littleQJacobiPoly n a b q :=
  QCalculus.littleQJacobiPoly_contiguous3 hq n a b

/-- **Proposition 4.2, Eq. (43) (`contiguousrelation4`)**: fourth contiguous relation for little
$q$-Jacobi polynomials over a field `K`. -/
theorem prop_4_2_contiguous4 {K : Type*} [Field K] {q a : K} (hq : q ≠ 0) {n : ℕ}
    (haq : TauCeti.qPochhammer (a * q) q (n + 1) ≠ 0)
    (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) (b : K) :
    Polynomial.C (b * q ^ (n + 1) * (1 - a * q ^ (n + 1))) *
        QCalculus.littleQJacobiPoly (n + 1) a b q =
      Polynomial.C (1 - a * b * q ^ (2 * n + 2)) * (1 - Polynomial.C (q * b) * Polynomial.X) *
        QCalculus.littleQJacobiPoly n a (q * b) q -
      Polynomial.C (1 - b * q ^ (n + 1)) * QCalculus.littleQJacobiPoly n a b q :=
  QCalculus.littleQJacobiPoly_contiguous4 hq haq hqn b

end Proposition42

/-! ### Monotonicity of zeros with respect to parameters (Theorem 3.1) -/

section Theorem31

/-- **Theorem 3.1 (`Thm:propertieslittleqjacobi`, strict increase in $b$)**: for $0 < q < 1$,
$0 < a$, $a q < 1$, and $b_1 < b_2 < q^{-1}$, every zero of $p_n(x; a, b_1 \mid q)$ is strictly
less than the corresponding zero of $p_n(x; a, b_2 \mid q)$. -/
theorem thm_3_1_strictRootLt_b {a b₁ b₂ q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₁₂ : b₁ < b₂) (hb₂ : b₂ * q < 1) (n : ℕ) :
    StrictRootLt (QCalculus.littleQJacobiPoly n a b₁ q)
      (QCalculus.littleQJacobiPoly n a b₂ q) := by
  have hb₁ : b₁ * q < 1 := (mul_lt_mul_of_pos_right hb₁₂ hq₀).trans hb₂
  have hp₁ := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₀ ha₁ hb₁ n
  have hp₂ := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₀ ha₁ hb₂ n
  have hratio_eq : ∀ m : ℕ,
      QCalculus.littleQJacobiWeight a b₂ q m / QCalculus.littleQJacobiWeight a b₁ q m =
        TauCeti.qPochhammer (b₂ * q) q m / TauCeti.qPochhammer (b₁ * q) q m := fun m ↦ by
    simp only [QCalculus.littleQJacobiWeight_def]
    field_simp [(TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le m).ne',
      (TauCeti.qPochhammer_pos hb₁ hq₀.le hq₁.le m).ne', (pow_pos (mul_pos ha₀ hq₀) m).ne']
  have hanti : StrictAnti
      (fun m : ℕ ↦ TauCeti.qPochhammer (b₂ * q) q m / TauCeti.qPochhammer (b₁ * q) q m) :=
    strictAnti_nat_of_succ_lt fun m ↦ by
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, mul_div_mul_comm]
      have hden : 0 < 1 - b₁ * q * q ^ m := sub_pos.mpr (mul_pow_lt_one hq₀ hq₁ hb₁ m)
      have hqm : 0 < q * q ^ m := mul_pos hq₀ (pow_pos hq₀ m)
      exact mul_lt_of_lt_one_right (div_pos (TauCeti.qPochhammer_pos hb₂ hq₀.le hq₁.le m)
        (TauCeti.qPochhammer_pos hb₁ hq₀.le hq₁.le m)) ((div_lt_one hden).mpr (by nlinarith))
  refine ⟨hp₁.ne_zero, hp₂.ne_zero, hp₁.splits, hp₂.splits,
    hp₁.natDegree_eq.trans hp₂.natDegree_eq.symm, fun i hi₁ hi₂ ↦ ?_⟩
  exact Polynomial.discrete_markov_root_strictMono (pow_right_strictAnti₀ hq₀ hq₁).injective
    (hasDiscreteMoments_littleQJacobi hq₀ hq₁ ha₀ ha₁ hb₁)
    (hasDiscreteMoments_littleQJacobi hq₀ hq₁ ha₀ ha₁ hb₂)
    (fun j k hjk ↦ by
      rw [hratio_eq j, hratio_eq k]
      exact hanti ((pow_right_strictAnti₀ hq₀ hq₁).lt_iff_gt.mp hjk))
    hp₁.natDegree_eq hp₂.natDegree_eq
    (discretePolyFunctional_littleQJacobi_orthog hq₀ hq₁ ha₀ ha₁ hb₁ n)
    (discretePolyFunctional_littleQJacobi_orthog hq₀ hq₁ ha₀ ha₁ hb₂ n) hi₁ hi₂

/-- Weak monotonicity in $b$ (`Theorem 3.1`): for $b_1 \le b_2 < q^{-1}$,
$p_n(x; a, b_1 \mid q) \ll p_n(x; a, b_2 \mid q)$. -/
theorem thm_3_1_rootLe_b {a b₁ b₂ q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ * q < 1) (n : ℕ) :
    RootLe (QCalculus.littleQJacobiPoly n a b₁ q) (QCalculus.littleQJacobiPoly n a b₂ q) := by
  rcases eq_or_lt_of_le hb₁₂ with rfl | hlt
  · have hp := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₀ ha₁ hb₂ n
    exact rootLe_refl hp.ne_zero hp.splits
  · exact (thm_3_1_strictRootLt_b hq₀ hq₁ ha₀ ha₁ hlt hb₂ n).rootLe

/-- **Theorem 3.1 (`Thm:propertieslittleqjacobi`, strict decrease in $a$)**: for $0 < q < 1$,
$0 < a_1 < a_2 < q^{-1}$, and $b q < 1$, every zero of $p_n(x; a_2, b \mid q)$ is strictly less
than the corresponding zero of $p_n(x; a_1, b \mid q)$. -/
theorem thm_3_1_strictRootLt_a {a₁ a₂ b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (ha₂ : a₂ * q < 1) (hb₁ : b * q < 1) (n : ℕ) :
    StrictRootLt (QCalculus.littleQJacobiPoly n a₂ b q)
      (QCalculus.littleQJacobiPoly n a₁ b q) := by
  have ha₁q : a₁ * q < 1 := (mul_lt_mul_of_pos_right ha₁₂ hq₀).trans ha₂
  have ha₂₀ : 0 < a₂ := ha₁.trans ha₁₂
  have hp₁ := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₁ ha₁q hb₁ n
  have hp₂ := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₂₀ ha₂ hb₁ n
  have hratio_eq : ∀ m : ℕ,
      QCalculus.littleQJacobiWeight a₂ b q m / QCalculus.littleQJacobiWeight a₁ b q m =
        (a₂ / a₁) ^ m := fun m ↦ by
    simp only [QCalculus.littleQJacobiWeight_def, div_pow, mul_pow]
    field_simp [(TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le m).ne',
      (TauCeti.qPochhammer_pos hb₁ hq₀.le hq₁.le m).ne',
      pow_ne_zero m ha₁.ne', pow_ne_zero m hq₀.ne']
  refine ⟨hp₂.ne_zero, hp₁.ne_zero, hp₂.splits, hp₁.splits,
    hp₂.natDegree_eq.trans hp₁.natDegree_eq.symm, fun i hi₂ hi₁ ↦ ?_⟩
  exact Polynomial.discrete_markov_root_strictAnti (pow_right_strictAnti₀ hq₀ hq₁).injective
    (hasDiscreteMoments_littleQJacobi hq₀ hq₁ ha₁ ha₁q hb₁)
    (hasDiscreteMoments_littleQJacobi hq₀ hq₁ ha₂₀ ha₂ hb₁)
    (fun j k hjk ↦ by
      rw [hratio_eq k, hratio_eq j]
      exact pow_lt_pow_right₀ ((one_lt_div ha₁).mpr ha₁₂)
        ((pow_right_strictAnti₀ hq₀ hq₁).lt_iff_gt.mp hjk))
    hp₁.natDegree_eq hp₂.natDegree_eq
    (discretePolyFunctional_littleQJacobi_orthog hq₀ hq₁ ha₁ ha₁q hb₁ n)
    (discretePolyFunctional_littleQJacobi_orthog hq₀ hq₁ ha₂₀ ha₂ hb₁ n) hi₁ hi₂

/-- Weak antitonicity in $a$ (`Theorem 3.1`): for $0 < a_1 \le a_2 < q^{-1}$,
$p_n(x; a_2, b \mid q) \ll p_n(x; a_1, b \mid q)$. -/
theorem thm_3_1_rootLe_a {a₁ a₂ b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ * q < 1) (hb₁ : b * q < 1) (n : ℕ) :
    RootLe (QCalculus.littleQJacobiPoly n a₂ b q) (QCalculus.littleQJacobiPoly n a₁ b q) := by
  rcases eq_or_lt_of_le ha₁₂ with rfl | hlt
  · have hp := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₁ ha₂ hb₁ n
    exact rootLe_refl hp.ne_zero hp.splits
  · exact (thm_3_1_strictRootLt_a hq₀ hq₁ ha₁ hlt ha₂ hb₁ n).rootLe

end Theorem31

/-! ### Theorem A and Theorem 3.2: interlacing and logarithmic mesh -/

section TheoremAAnd32

/-- **Theorem A, Eq. (23) (`eq:interlacing1`)**: for $0 < q < 1$, $0 < a$, $a q < 1$, and
$b q < 1$, $p_{n+1}(x; a, b \mid q) \prec p_n(x; a, q b \mid q)$. -/
theorem thm_A_interlacing1 {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₁ : b * q < 1) (n : ℕ) :
    StrictInterlaces (QCalculus.littleQJacobiPoly (n + 1) a b q)
      (QCalculus.littleQJacobiPoly n a (q * b) q) := by
  have haq₀ := mul_pos ha₀ hq₀
  have hqb₁ := mul_q_lt_one hq₀ hq₁ hb₁
  have hpr := littleQJacobiPoly_strictInterlaces_pred hq₀ hq₁ ha₀ ha₁ hb₁ n
  have hp_ioo := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₀ ha₁ hb₁ (n + 1)
  have hdeg_n := QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ haq₀ ha₁ hb₁ n
  refine strictInterlaces_succ_of_same_sign_at_roots hp_ioo.natDegree_eq hdeg_n
    (QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ haq₀ ha₁ hqb₁ n)
    (QCalculus.mul_leadingCoeff_littleQJacobiPoly_pos hq₀ hq₁ haq₀ ha₁ hb₁ (n + 1))
    (QCalculus.mul_leadingCoeff_littleQJacobiPoly_pos hq₀ hq₁ haq₀ ha₁ hb₁ n)
    (QCalculus.mul_leadingCoeff_littleQJacobiPoly_pos hq₀ hq₁ haq₀ ha₁ hqb₁ n) hpr fun z hz ↦ ?_
  have hz_ioo := hp_ioo.root_mem hz
  have hz_eval : (QCalculus.littleQJacobiPoly (n + 1) a b q).eval z = 0 :=
    (Polynomial.mem_roots hp_ioo.ne_zero).mp hz
  have hr_ne := eval_right_ne_zero_of_strictInterlaces hp_ioo.natDegree_eq hdeg_n hpr hz
  have hc4 := congrArg (Polynomial.eval z) (QCalculus.littleQJacobiPoly_contiguous4 hq₀.ne'
    (TauCeti.qPochhammer_pos ha₁ hq₀.le hq₁.le (n + 1)).ne'
    (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le (n + 1)).ne' b)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, hz_eval, mul_zero] at hc4
  have hA : 0 < (1 - a * b * q ^ (2 * n + 2)) * (1 - q * b * z) :=
    mul_pos (sub_pos.mpr (ab_pow_lt_one hq₀ hq₁ ha₀ ha₁ hb₁ (2 * n)))
      (by simpa [pow_one, mul_comm q b] using one_sub_b_pow_mul_pos hq₀ hq₁ hb₁ hz_ioo.1 hz_ioo.2 0)
  have hB : 0 < 1 - b * q ^ (n + 1) := by
    rw [pow_succ', ← mul_assoc, mul_comm b q, mul_comm q b]
    exact sub_pos.mpr (mul_pow_lt_one hq₀ hq₁ hb₁ n)
  have heq : (1 - a * b * q ^ (2 * n + 2)) * (1 - q * b * z) *
      ((QCalculus.littleQJacobiPoly n a (q * b) q).eval z *
        (QCalculus.littleQJacobiPoly n a b q).eval z) =
      (1 - b * q ^ (n + 1)) * ((QCalculus.littleQJacobiPoly n a b q).eval z) ^ 2 := by
    linear_combination -hc4 * (QCalculus.littleQJacobiPoly n a b q).eval z
  exact pos_of_mul_pos_right (heq ▸ mul_pos hB (sq_pos_of_ne_zero hr_ne)) hA.le

/-- **Theorem A, Eq. (24) (`eq:interlacing2`)**: for $0 < q < 1$, $0 < a$, $a q < 1$, and
$b q < 1$, $p_{n+1}(x; a, b \mid q) \prec p_n(x; a, q^2 b \mid q)$. -/
theorem thm_A_interlacing2 {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₁ : b * q < 1) (n : ℕ) :
    StrictInterlaces (QCalculus.littleQJacobiPoly (n + 1) a b q)
      (QCalculus.littleQJacobiPoly n a (q ^ 2 * b) q) := by
  have haq₀ := mul_pos ha₀ hq₀
  have hq2b₁ := mul_q2_lt_one hq₀ hq₁ hb₁
  have hpr := littleQJacobiPoly_strictInterlaces_pred hq₀ hq₁ ha₀ ha₁ hb₁ n
  have hp_ioo := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₀ ha₁ hb₁ (n + 1)
  have hdeg_n := QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ haq₀ ha₁ hb₁ n
  refine strictInterlaces_succ_of_same_sign_at_roots hp_ioo.natDegree_eq hdeg_n
    (QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ haq₀ ha₁ hq2b₁ n)
    (QCalculus.mul_leadingCoeff_littleQJacobiPoly_pos hq₀ hq₁ haq₀ ha₁ hb₁ (n + 1))
    (QCalculus.mul_leadingCoeff_littleQJacobiPoly_pos hq₀ hq₁ haq₀ ha₁ hb₁ n)
    (QCalculus.mul_leadingCoeff_littleQJacobiPoly_pos hq₀ hq₁ haq₀ ha₁ hq2b₁ n) hpr fun z hz ↦ ?_
  have hz_ioo := hp_ioo.root_mem hz
  have hz_eval : (QCalculus.littleQJacobiPoly (n + 1) a b q).eval z = 0 :=
    (Polynomial.mem_roots hp_ioo.ne_zero).mp hz
  have hr_ne := eval_right_ne_zero_of_strictInterlaces hp_ioo.natDegree_eq hdeg_n hpr hz
  obtain ⟨γ, hγ, hchr⟩ :=
    QCalculus.littleQJacobiPoly_christoffel_two hq₀ hq₁ haq₀ ha₁ hb₁ n hz_eval
  have hA : 0 < (1 - b * q * z) * (1 - b * q ^ 2 * z) :=
    mul_pos (by simpa [pow_one] using one_sub_b_pow_mul_pos hq₀ hq₁ hb₁ hz_ioo.1 hz_ioo.2 0)
      (one_sub_b_pow_mul_pos hq₀ hq₁ hb₁ hz_ioo.1 hz_ioo.2 1)
  have heq : (1 - b * q * z) * (1 - b * q ^ 2 * z) *
      ((QCalculus.littleQJacobiPoly n a (q ^ 2 * b) q).eval z *
        (QCalculus.littleQJacobiPoly n a b q).eval z) =
      γ * ((QCalculus.littleQJacobiPoly n a b q).eval z) ^ 2 := by
    linear_combination hchr * (QCalculus.littleQJacobiPoly n a b q).eval z
  exact pos_of_mul_pos_right (heq ▸ mul_pos hγ (sq_pos_of_ne_zero hr_ne)) hA.le

/-- **Theorem 3.2 (`Thm:propertieslittleqjacobi2`, logarithmic mesh on $(0, \infty)$)**:
for $0 < q < 1$, $0 < a$, $a q < 1$, and $b q < 1$,
$p_n(x; a, b \mid q) \in \mathbb{P}_n^q(\mathbb{R}_{>0})$. -/
theorem thm_3_2_inLogMeshClass_Ioi {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₁ : b * q < 1) (n : ℕ) :
    InLogMeshClass q (Set.Ioi 0) n (QCalculus.littleQJacobiPoly n a b q) := by
  have hp_ioi : HasAllRootsIn (Set.Ioi 0) n (QCalculus.littleQJacobiPoly n a b q) :=
    (littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₀ ha₁ hb₁ n).mono Set.Ioo_subset_Ioi_self
  rw [inLogMeshClass_Ioi_iff_strictInterlaces_comp_q hq₀ hq₁ hp_ioi]
  cases n with
  | zero => simpa [QCalculus.littleQJacobiPoly_zero] using strictInterlaces_one_one
  | succ m =>
    have hqb₁ := mul_q_lt_one hq₀ hq₁ hb₁
    set p := QCalculus.littleQJacobiPoly (m + 1) a b q
    set pq := p.comp (Polynomial.C q * Polynomial.X)
    set s := QCalculus.littleQJacobiPoly m a (q * b) q
    have hc₀ : 0 < 1 - a * b * q ^ (2 * m + 3) :=
      sub_pos.mpr (ab_pow_lt_one hq₀ hq₁ ha₀ ha₁ hb₁ (2 * m + 1))
    have hα : 0 < q ^ (m + 1) * (1 - a * b * q ^ (m + 2)) :=
      mul_pos (pow_pos hq₀ (m + 1)) (sub_pos.mpr (ab_pow_lt_one hq₀ hq₁ ha₀ ha₁ hb₁ m))
    have hβ : 0 < 1 - q ^ (m + 1) := sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero m))
    have hjt := lemma_4_1_deg_eq_const
      (littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₀ ha₁ hqb₁ (m + 1))
      (littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₀ ha₁ hqb₁ m)
      (littleQJacobiPoly_strictInterlaces_pred hq₀ hq₁ ha₀ ha₁ hqb₁ m) hα.ne' hβ.ne'
    have hpqs_mul : StrictInterlaces (Polynomial.C (1 - a * b * q ^ (2 * m + 3)) * pq) s := by
      have hcomm : Polynomial.C (q ^ (m + 1) * (1 - a * b * q ^ (m + 2))) *
            QCalculus.littleQJacobiPoly (m + 1) a (q * b) q + Polynomial.C (1 - q ^ (m + 1)) * s =
          Polynomial.C (1 - a * b * q ^ (2 * m + 3)) * pq := by
        rw [add_comm]; exact (QCalculus.littleQJacobiPoly_contiguous3_shift hq₀.ne' m a b).symm
      rw [← hcomm]; exact hjt.2.2.1
    have hpqs : StrictInterlaces pq s := by
      have h1 := hpqs_mul.C_mul_left (inv_ne_zero hc₀.ne')
      rwa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc₀.ne', Polynomial.C_1, one_mul] at h1
    have hlt : StrictRootLt p pq := by
      have hsort := sortedRootsAsc_comp_C_mul_pos hp_ioi.splits hq₀
      refine ⟨hp_ioi.ne_zero, hpqs.ne_zero_left, hp_ioi.splits, hpqs.splits_left, ?_, ?_⟩
      · rw [← length_sortedRootsAsc_of_splits hp_ioi.splits,
          ← length_sortedRootsAsc_of_splits hpqs.splits_left, hsort, List.length_map]
      · intro k hkp _
        simp only [pq, hsort, List.getElem_map]
        have hrk : 0 < (sortedRootsAsc p)[k] :=
          hp_ioi.root_mem (mem_sortedRootsAsc.mp (List.getElem_mem hkp))
        exact (lt_inv_mul_iff₀ hq₀).mpr (by nlinarith)
    exact strictInterlaces_of_common_interlacer_right hlt
      (thm_A_interlacing1 hq₀ hq₁ ha₀ ha₁ hb₁ m) hpqs

/-- **Theorem 3.2 (`Thm:propertieslittleqjacobi2`, logarithmic mesh on $(0, 1)$)**:
for $0 < q < 1$, $0 < a$, $a q < 1$, and $b q < 1$,
$p_n(x; a, b \mid q) \in \mathbb{P}_n^q((0, 1))$. -/
theorem thm_3_2_inLogMeshClass {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₁ : b * q < 1) (n : ℕ) :
    InLogMeshClass q (Set.Ioo 0 1) n (QCalculus.littleQJacobiPoly n a b q) :=
  ⟨littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₀ ha₁ hb₁ n,
   (thm_3_2_inLogMeshClass_Ioi hq₀ hq₁ ha₀ ha₁ hb₁ n).2⟩

/-- **Theorem 3.2(i) (`thm:interlacing2`)**: for $0 < q < 1$, $0 < a$, $a q < 1$, $b q < 1$, and
$1 \le n$, $p_n(x; a, b \mid q) \prec p_{n-1}(x; q a, q b \mid q)$. -/
theorem thm_3_2_i {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₁ : b * q < 1) {n : ℕ} (hn : 1 ≤ n) :
    StrictInterlaces (QCalculus.littleQJacobiPoly n a b q)
      (QCalculus.littleQJacobiPoly (n - 1) (q * a) (q * b) q) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hint := prop_2_6_qDeriv_strictInterlaces hq₀ hq₁ hn
    (thm_3_2_inLogMeshClass_Ioi hq₀ hq₁ ha₀ ha₁ hb₁ (m + 1))
  have h1aq : 1 - a * q ≠ 0 := (sub_pos.mpr ha₁).ne'
  rw [QCalculus.polyQDeriv_littleQJacobiPoly hq₀.ne' hq₁.ne h1aq
    (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le (m + 1)).ne' b] at hint
  set c : ℝ := q * ((1 - (q ^ (m + 1))⁻¹) * (1 - a * b * q ^ (m + 2))) / ((1 - q) * (1 - a * q))
  have hc : c ≠ 0 := by
    have hqinv : 1 - (q ^ (m + 1))⁻¹ ≠ 0 := by
      have : 1 < (q ^ (m + 1))⁻¹ :=
        (one_lt_inv₀ (pow_pos hq₀ (m + 1))).mpr (pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero m))
      linarith
    exact div_ne_zero (mul_ne_zero hq₀.ne' (mul_ne_zero hqinv
      (sub_pos.mpr (ab_pow_lt_one hq₀ hq₁ ha₀ ha₁ hb₁ m)).ne'))
      (mul_ne_zero (sub_pos.mpr hq₁).ne' h1aq)
  have h2 := hint.C_mul_right (inv_ne_zero hc)
  rw [Nat.add_sub_cancel]
  rwa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, one_mul] at h2

/-- **Theorem A, Eq. (25) (`eq:interlacing3`)**: for $0 < q < 1$, $0 < a$, $a q < 1$, and
$b q < 1$, $p_n(x; a, q^2 b \mid q) \prec p_n(x; q a, q b \mid q)$. -/
theorem thm_A_interlacing3 {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₁ : b * q < 1) (n : ℕ) :
    StrictInterlaces (QCalculus.littleQJacobiPoly n a (q ^ 2 * b) q)
      (QCalculus.littleQJacobiPoly n (q * a) (q * b) q) := by
  cases n with
  | zero => simpa [QCalculus.littleQJacobiPoly_zero] using strictInterlaces_one_one
  | succ m =>
    have hqa₀ := mul_pos hq₀ ha₀; have hqa₁ := mul_q_lt_one hq₀ hq₁ ha₁
    have hqb₁ := mul_q_lt_one hq₀ hq₁ hb₁; have hq2b₁ := mul_q2_lt_one hq₀ hq₁ hb₁
    have hq2a₀ := mul_pos (pow_pos hq₀ 2) ha₀; have hq2a₁ := mul_q2_lt_one hq₀ hq₁ ha₁
    have hPR : StrictInterlaces (QCalculus.littleQJacobiPoly (m + 1) (q * a) (q * b) q)
        (QCalculus.littleQJacobiPoly m (q ^ 2 * a) (q ^ 2 * b) q) := by
      simpa [sq, mul_assoc] using thm_3_2_i hq₀ hq₁ hqa₀ hqa₁ hqb₁ (Nat.succ_pos m)
    have hP_ioo := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ hqa₀ hqa₁ hqb₁ (m + 1)
    have hR_deg := QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ (mul_pos hq2a₀ hq₀)
      hq2a₁ hq2b₁ m
    have hG_deg := QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ (mul_pos ha₀ hq₀)
      ha₁ hq2b₁ (m + 1)
    have hc1 := QCalculus.littleQJacobiPoly_contiguous1 hq₀.ne'
      (TauCeti.qPochhammer_pos ha₁ hq₀.le hq₁.le (m + 2)).ne'
      (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le (m + 1)).ne' b
    have hc_pos := contiguous1_coeff_pos hq₀ hq₁ ha₀ ha₁ hb₁ m
    have hsm1 : (-1 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (by norm_num)
    obtain ⟨hbr, hcop, hG'0⟩ := brandenInterlaces_of_eval_sign_at_roots hP_ioo.natDegree_eq
      hR_deg hG_deg (Or.inr rfl)
      (QCalculus.mul_leadingCoeff_littleQJacobiPoly_pos hq₀ hq₁
        (mul_pos hqa₀ hq₀) hqa₁ hqb₁ (m + 1))
      (QCalculus.mul_leadingCoeff_littleQJacobiPoly_pos hq₀ hq₁ (mul_pos hq2a₀ hq₀) hq2a₁ hq2b₁ m)
      (QCalculus.mul_leadingCoeff_littleQJacobiPoly_pos hq₀ hq₁ (mul_pos ha₀ hq₀) ha₁ hq2b₁ (m + 1))
      hPR fun z hz ↦ by
        have hz_pos : 0 < z := (hP_ioo.root_mem hz).1
        have hPz : (QCalculus.littleQJacobiPoly (m + 1) (q * a) (q * b) q).eval z = 0 :=
          (Polynomial.mem_roots hP_ioo.ne_zero).mp hz
        have hRz_ne := eval_right_ne_zero_of_strictInterlaces hP_ioo.natDegree_eq hR_deg hPR hz
        have hev := congrArg (Polynomial.eval z) hc1
        simp only [Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, hPz, sub_zero] at hev
        have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hval : ((-1 : ℝ) ^ (m + 1) *
              (QCalculus.littleQJacobiPoly (m + 1) a (q ^ 2 * b) q).eval z) *
            ((-1 : ℝ) ^ m * (QCalculus.littleQJacobiPoly m (q ^ 2 * a) (q ^ 2 * b) q).eval z) =
            (a * (1 - q ^ (m + 1)) * (1 - a * b * q ^ (m + 4)) /
              (q ^ ((m : ℤ) - 1) * (1 - a * q) * (1 - a * q ^ 2)) * z) *
            ((QCalculus.littleQJacobiPoly m (q ^ 2 * a) (q ^ 2 * b) q).eval z) ^ 2 := by
          calc
            ((-1 : ℝ) ^ (m + 1) *
                (QCalculus.littleQJacobiPoly (m + 1) a (q ^ 2 * b) q).eval z) *
              ((-1 : ℝ) ^ m * (QCalculus.littleQJacobiPoly m (q ^ 2 * a) (q ^ 2 * b) q).eval z)
                = ((-1 : ℝ) ^ m) ^ 2 *
                  (-(QCalculus.littleQJacobiPoly (m + 1) a (q ^ 2 * b) q).eval z *
                    (QCalculus.littleQJacobiPoly m (q ^ 2 * a) (q ^ 2 * b) q).eval z) := by
                  rw [pow_succ']; ring
            _ = (a * (1 - q ^ (m + 1)) * (1 - a * b * q ^ (m + 4)) /
                  (q ^ ((m : ℤ) - 1) * (1 - a * q) * (1 - a * q ^ 2)) * z) *
                ((QCalculus.littleQJacobiPoly m (q ^ 2 * a) (q ^ 2 * b) q).eval z) ^ 2 := by
                  rw [hsq, one_mul, hev]; ring
        rw [hval]
        exact mul_pos (mul_pos hc_pos hz_pos) (sq_pos_of_ne_zero hRz_ne)
    have hint' := strictInterlaces_of_brandenInterlaces_eq hG'0
      (mul_ne_zero (Polynomial.C_ne_zero.mpr hsm1) hP_ioo.ne_zero) hbr
      (by rw [Polynomial.natDegree_C_mul hsm1, Polynomial.natDegree_C_mul hsm1,
        hP_ioo.natDegree_eq, hG_deg]) hcop
    have hres := (hint'.C_mul_left hsm1).C_mul_right hsm1
    rwa [neg_one_pow_mul_cancel, neg_one_pow_mul_cancel] at hres

/-- **Theorem 3.2(ii) (`thm:interlacing1`)**: for $0 < q < 1$, $0 < a$, $a q < 1$, and $b q < 1$,
$p_n(x; a, q^2 b \mid q) \prec p_n(x; q^2 a, b \mid q)$. -/
theorem thm_3_2_ii {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₁ : b * q < 1) (n : ℕ) :
    StrictInterlaces (QCalculus.littleQJacobiPoly n a (q ^ 2 * b) q)
      (QCalculus.littleQJacobiPoly n (q ^ 2 * a) b q) := by
  cases n with
  | zero => simpa [QCalculus.littleQJacobiPoly_zero] using strictInterlaces_one_one
  | succ m =>
    have haq₀ := mul_pos ha₀ hq₀
    have hqa₀ := mul_pos hq₀ ha₀; have hqa₁ := mul_q_lt_one hq₀ hq₁ ha₁
    have hqb₁ := mul_q_lt_one hq₀ hq₁ hb₁
    have hq2a₀ := mul_pos (pow_pos hq₀ 2) ha₀; have hq2a₁ := mul_q2_lt_one hq₀ hq₁ ha₁
    have hq2b₁ := mul_q2_lt_one hq₀ hq₁ hb₁
    have hlt : StrictRootLt (QCalculus.littleQJacobiPoly (m + 1) a (q ^ 2 * b) q)
        (QCalculus.littleQJacobiPoly (m + 1) (q ^ 2 * a) b q) := by
      rcases lt_or_ge b 1 with hb_lt | hb_ge
      · have h1 := (thm_A_interlacing3 hq₀ hq₁ ha₀ ha₁ hb₁ (m + 1)).strictRootLt
          (by rw [QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ (mul_pos hqa₀ hq₀)
            hqa₁ hqb₁ (m + 1),
            QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ haq₀ ha₁ hq2b₁ (m + 1)])
        have hbq_lt : (b / q) * q < 1 := by rwa [div_mul_cancel₀ b hq₀.ne']
        have h2_int := thm_A_interlacing3 hq₀ hq₁ hqa₀ hqa₁ hbq_lt (m + 1)
        have hrew1 : q ^ 2 * (b / q) = q * b := by field_simp [hq₀.ne']
        have hrew2 : q * (q * a) = q ^ 2 * a := by ring
        have hrew3 : q * (b / q) = b := by field_simp [hq₀.ne']
        rw [hrew1, hrew2, hrew3] at h2_int
        have h2 := h2_int.strictRootLt
          (by rw [QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ (mul_pos hq2a₀ hq₀)
            hq2a₁ hb₁ (m + 1),
            QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ (mul_pos hqa₀ hq₀)
              hqa₁ hqb₁ (m + 1)])
        exact h1.trans_rootLe h2.rootLe
      · have hq2_lt : q ^ 2 < 1 := pow_lt_one₀ hq₀.le hq₁ (by norm_num)
        have h1 := thm_3_1_strictRootLt_b hq₀ hq₁ ha₀ ha₁ (b₁ := q ^ 2 * b) (by nlinarith)
          hb₁ (m + 1)
        have h2 := thm_3_1_strictRootLt_a hq₀ hq₁ hq2a₀ (a₂ := a) (by nlinarith) ha₁ hb₁ (m + 1)
        exact h1.trans_rootLe h2.rootLe
    have hright1 : StrictInterlaces (QCalculus.littleQJacobiPoly (m + 1) a (q ^ 2 * b) q)
        (QCalculus.littleQJacobiPoly m (q ^ 2 * a) (q ^ 2 * b) q) := by
      have hc1 := QCalculus.littleQJacobiPoly_contiguous1 hq₀.ne'
        (TauCeti.qPochhammer_pos ha₁ hq₀.le hq₁.le (m + 2)).ne'
        (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le (m + 1)).ne' b
      have hc_pos := contiguous1_coeff_pos hq₀ hq₁ ha₀ ha₁ hb₁ m
      set c := a * (1 - q ^ (m + 1)) * (1 - a * b * q ^ (m + 4)) /
        (q ^ ((m : ℤ) - 1) * (1 - a * q) * (1 - a * q ^ 2))
      have hPR : StrictInterlaces (QCalculus.littleQJacobiPoly (m + 1) (q * a) (q * b) q)
          (QCalculus.littleQJacobiPoly m (q ^ 2 * a) (q ^ 2 * b) q) := by
        simpa [sq, mul_assoc] using thm_3_2_i hq₀ hq₁ hqa₀ hqa₁ hqb₁ (Nat.succ_pos m)
      have hlc_prod : 0 < (QCalculus.littleQJacobiPoly (m + 1) a (q ^ 2 * b) q).leadingCoeff *
          (QCalculus.littleQJacobiPoly (m + 1) (q * a) (q * b) q).leadingCoeff := by
        have h1 := QCalculus.mul_leadingCoeff_littleQJacobiPoly_pos hq₀ hq₁ haq₀ ha₁ hq2b₁ (m + 1)
        have h2 := QCalculus.mul_leadingCoeff_littleQJacobiPoly_pos hq₀ hq₁ (mul_pos hqa₀ hq₀)
          hqa₁ hqb₁ (m + 1)
        have hsq : ((-1 : ℝ) ^ (m + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        nlinarith [mul_pos h1 h2]
      exact (lemma_4_1_deg_eq (A := 1) (B := -(Polynomial.C c * Polynomial.X))
        (littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ hqa₀ hqa₁ hqb₁ (m + 1))
        (littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ hq2a₀ hq2a₁ hq2b₁ m) hPR
        (Or.inr fun x hx ↦ by
          simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          nlinarith [hx.1])
        (by linear_combination -hc1)
        (QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ haq₀ ha₁ hq2b₁ (m + 1))
        fun _ _ ↦ by simpa using hlc_prod).2.2.1
    exact strictInterlaces_of_common_interlacer_right hlt hright1
      (thm_A_interlacing2 hq₀ hq₁ hq2a₀ hq2a₁ hb₁ m)

/-- **Theorem 3.2(iii) (`thm:interlacing3`)**: for $0 < q < 1$, $0 < a$, $a q < 1$, and $b < 0$,
$p_n(x; a, b \mid q) \prec p_n(x; a, q^2 b \mid q)$. -/
theorem thm_3_2_iii {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb : b < 0) (n : ℕ) :
    StrictInterlaces (QCalculus.littleQJacobiPoly n a b q)
      (QCalculus.littleQJacobiPoly n a (q ^ 2 * b) q) := by
  have hb₁ : b * q < 1 := (mul_neg_of_neg_of_pos hb hq₀).trans zero_lt_one
  have hq2b₁ := mul_q2_lt_one hq₀ hq₁ hb₁
  have hq2 : q ^ 2 < 1 := pow_lt_one₀ hq₀.le hq₁ (by norm_num)
  exact strictInterlaces_of_common_interlacer_left
    (thm_3_1_strictRootLt_b hq₀ hq₁ ha₀ ha₁ (by nlinarith) hq2b₁ n)
    (littleQJacobiPoly_strictInterlaces_pred hq₀ hq₁ ha₀ ha₁ hb₁ n)
    (thm_A_interlacing2 hq₀ hq₁ ha₀ ha₁ hb₁ n)

end TheoremAAnd32

/-! ### Continuous parameter interlacing (Corollary 3.3) -/

section Corollary33

/-- **Corollary 3.3(i) (`thm:continuousinterlacing1`, sharp repaired strict form)**: for
$0 < q < 1$, $0 < a$, $a q < 1$, $0 \le b$, $b q < 1$, $q^2 \le t_1, t_2 \le 1$, $t_1 t_2 \ne 1$,
and $b > 0 \lor t_2 < 1$ (excluding the degenerate identity $b = 0, t_2 = 1$),
$p_n(x; a, t_1 b \mid q) \prec p_n(x; t_2 a, b \mid q)$. -/
theorem cor_3_3_i {a b q t₁ t₂ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₀ : 0 ≤ b) (hb₁ : b * q < 1)
    (ht₁_lo : q ^ 2 ≤ t₁) (ht₁_hi : t₁ ≤ 1) (ht₂_lo : q ^ 2 ≤ t₂) (ht₂_hi : t₂ ≤ 1)
    (ht₁₂ : t₁ * t₂ ≠ 1) (hndeg : 0 < b ∨ t₂ < 1) (n : ℕ) :
    StrictInterlaces (QCalculus.littleQJacobiPoly n a (t₁ * b) q)
      (QCalculus.littleQJacobiPoly n (t₂ * a) b q) := by
  have ht₂₀ : 0 < t₂ := (pow_pos hq₀ 2).trans_le ht₂_lo
  have ht₁b₁ : (t₁ * b) * q < 1 := by
    have := mul_le_of_le_one_left hb₀ ht₁_hi; nlinarith
  have ht₂a₀ : 0 < t₂ * a := mul_pos ht₂₀ ha₀
  have ht₂a₁ : (t₂ * a) * q < 1 := by
    have := mul_le_of_le_one_left ha₀.le ht₂_hi; nlinarith
  have hq2a₀ := mul_pos (pow_pos hq₀ 2) ha₀; have hq2a₁ := mul_q2_lt_one hq₀ hq₁ ha₁
  have hq2b₁ := mul_q2_lt_one hq₀ hq₁ hb₁
  have hPR : StrictRootLt (QCalculus.littleQJacobiPoly n a (t₁ * b) q)
      (QCalculus.littleQJacobiPoly n (t₂ * a) b q) := by
    rcases eq_or_lt_of_le ht₂_hi with rfl | ht₂_lt
    · have ht₁_lt : t₁ < 1 := lt_of_le_of_ne ht₁_hi fun h ↦ ht₁₂ (by rw [h]; ring)
      have hb_pos : 0 < b := hndeg.resolve_right (lt_irrefl 1)
      simpa using thm_3_1_strictRootLt_b hq₀ hq₁ ha₀ ha₁ (mul_lt_of_lt_one_left hb_pos ht₁_lt) hb₁ n
    · exact (thm_3_1_rootLe_b hq₀ hq₁ ha₀ ha₁ (mul_le_of_le_one_left hb₀ ht₁_hi) hb₁
        n).trans_strictRootLt
        (thm_3_1_strictRootLt_a hq₀ hq₁ ht₂a₀ (mul_lt_of_lt_one_left ha₀ ht₂_lt) ha₁ hb₁ n)
  exact strictInterlaces_of_sandwich
    (thm_3_1_rootLe_b hq₀ hq₁ ha₀ ha₁ (mul_le_mul_of_nonneg_right ht₁_lo hb₀) ht₁b₁ n) hPR
    (thm_3_1_rootLe_a hq₀ hq₁ hq2a₀ (mul_le_mul_of_nonneg_right ht₂_lo ha₀.le) ht₂a₁ hb₁ n)
    (thm_3_2_ii hq₀ hq₁ ha₀ ha₁ hb₁ n)
    (by rw [QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ (mul_pos hq2a₀ hq₀) hq2a₁ hb₁ n,
      QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ (mul_pos ha₀ hq₀) ha₁ hq2b₁ n])

/-- **Corollary 3.3(i), weak form**: for $0 < q < 1$, $0 < a$, $a q < 1$, $0 \le b$, $b q < 1$,
and $q^2 \le t_1, t_2 \le 1$,
$p_n(x; a, t_1 b \mid q) \preccurlyeq p_n(x; t_2 a, b \mid q)$. -/
theorem cor_3_3_i_weak {a b q t₁ t₂ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb₀ : 0 ≤ b) (hb₁ : b * q < 1)
    (ht₁_lo : q ^ 2 ≤ t₁) (ht₁_hi : t₁ ≤ 1) (ht₂_lo : q ^ 2 ≤ t₂) (ht₂_hi : t₂ ≤ 1) (n : ℕ) :
    WeakInterlaces (QCalculus.littleQJacobiPoly n a (t₁ * b) q)
      (QCalculus.littleQJacobiPoly n (t₂ * a) b q) := by
  by_cases h1 : t₁ * t₂ = 1
  · have ht₁0 : 0 < t₁ := (pow_pos hq₀ 2).trans_le ht₁_lo
    have ht₁1 : t₁ = 1 := by nlinarith
    have ht₂1 : t₂ = 1 := by nlinarith
    subst ht₁1; subst ht₂1; simp only [one_mul]
    have hp := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₀ ha₁ hb₁ n
    exact weakInterlaces_refl hp.ne_zero hp.splits
  · by_cases h2 : 0 < b ∨ t₂ < 1
    · exact (cor_3_3_i hq₀ hq₁ ha₀ ha₁ hb₀ hb₁ ht₁_lo ht₁_hi ht₂_lo ht₂_hi h1 h2 n).weakInterlaces
    · push Not at h2
      have hb_eq : b = 0 := le_antisymm h2.1 hb₀
      have ht₂_eq : t₂ = 1 := le_antisymm ht₂_hi h2.2
      subst hb_eq; subst ht₂_eq; simp only [mul_zero, one_mul]
      have hp := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₀ ha₁ hb₁ n
      exact weakInterlaces_refl hp.ne_zero hp.splits

/-- **Corollary 3.3(ii) (`thm:continuousinterlacing2`, sharp strict form)**: for $0 < q < 1$,
$0 < a$, $a q < 1$, $b < 0$, and $q^2 \le t_1 < 1$,
$p_n(x; a, b \mid q) \prec p_n(x; a, t_1 b \mid q)$. -/
theorem cor_3_3_ii {a b q t₁ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb : b < 0)
    (ht₁_lo : q ^ 2 ≤ t₁) (ht₁_lt : t₁ < 1) (n : ℕ) :
    StrictInterlaces (QCalculus.littleQJacobiPoly n a b q)
      (QCalculus.littleQJacobiPoly n a (t₁ * b) q) := by
  have hb₁ : b * q < 1 := (mul_neg_of_neg_of_pos hb hq₀).trans zero_lt_one
  have ht₁b₁ : (t₁ * b) * q < 1 :=
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ((pow_pos hq₀ 2).trans_le ht₁_lo) hb)
      hq₀).trans zero_lt_one
  have hq2b₁ := mul_q2_lt_one hq₀ hq₁ hb₁
  have hp := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₀ ha₁ hb₁ n
  exact strictInterlaces_of_sandwich (rootLe_refl hp.ne_zero hp.splits)
    (thm_3_1_strictRootLt_b hq₀ hq₁ ha₀ ha₁ (by nlinarith) ht₁b₁ n)
    (thm_3_1_rootLe_b hq₀ hq₁ ha₀ ha₁ (by nlinarith) hq2b₁ n)
    (thm_3_2_iii hq₀ hq₁ ha₀ ha₁ hb n)
    (by rw [QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ (mul_pos ha₀ hq₀) ha₁ hq2b₁ n,
      QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ (mul_pos ha₀ hq₀) ha₁ hb₁ n])

/-- **Corollary 3.3(ii), weak form**: for $0 < q < 1$, $0 < a$, $a q < 1$, $b < 0$, and
$q^2 \le t_1 \le 1$, $p_n(x; a, b \mid q) \preccurlyeq p_n(x; a, t_1 b \mid q)$. -/
theorem cor_3_3_ii_weak {a b q t₁ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) (hb : b < 0)
    (ht₁_lo : q ^ 2 ≤ t₁) (ht₁_hi : t₁ ≤ 1) (n : ℕ) :
    WeakInterlaces (QCalculus.littleQJacobiPoly n a b q)
      (QCalculus.littleQJacobiPoly n a (t₁ * b) q) := by
  rcases eq_or_lt_of_le ht₁_hi with rfl | hlt
  · simp only [one_mul]
    have hp := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₀ ha₁
      ((mul_neg_of_neg_of_pos hb hq₀).trans zero_lt_one) n
    exact weakInterlaces_refl hp.ne_zero hp.splits
  · exact (cor_3_3_ii hq₀ hq₁ ha₀ ha₁ hb ht₁_lo hlt n).weakInterlaces

end Corollary33

/-! ### Non-orthogonal factorizations (Propositions 3.4 and 3.5) -/

section NonOrthogonalFactorizations

/-- The polynomial factor $E_k(x) = \prod_{j=1}^k (1 - q^{-j} x) = {}_1\phi_0(q^{-k}; \cdot; q, x)$
(`Eq. (26)`). -/
noncomputable def littleQJacobiFactorE {K : Type*} [Field K] (k : ℕ) (q : K) : K[X] :=
  QCalculus.phi10Poly k q

/-- Product formula `E_k(x) = ∏ j ∈ Finset.range k, (1 - q^{-(j+1)} x)` (`Eq. (26)`). -/
theorem littleQJacobiFactorE_eq_prod {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {k : ℕ}
    (hqk : TauCeti.qPochhammer q q k ≠ 0) :
    littleQJacobiFactorE k q =
      ∏ j ∈ Finset.range k, (1 - Polynomial.C (q ^ (-(j + 1 : ℤ))) * Polynomial.X) := by
  rw [littleQJacobiFactorE, QCalculus.phi10Poly_eq_prod hq hqk]
  refine Finset.prod_nbij (· - 1)
    (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
    (fun i hi j hj hij ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj; dsimp only at hij; omega)
    (fun j hj ↦ ⟨j + 1, by
      simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega, by
      dsimp only; omega⟩)
    fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [show (((j - 1 : ℕ) : ℤ) + 1) = (j : ℤ) by omega, zpow_neg, zpow_natCast]

private lemma littleQJacobiFactorE_comp_C_q {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {k : ℕ}
    (hqk : TauCeti.qPochhammer q q k ≠ 0) :
    (littleQJacobiFactorE k q).comp (Polynomial.C q * Polynomial.X) =
      ∏ j ∈ Finset.range k, (1 - Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) := by
  rw [littleQJacobiFactorE_eq_prod hq hqk, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  rw [show q ^ (-(j + 1 : ℤ)) * q = q ^ (-(j + 1 : ℤ)) * q ^ (1 : ℤ) by rw [zpow_one],
    ← zpow_add₀ hq, show -(j + 1 : ℤ) + 1 = -(j : ℤ) by omega]

private lemma prop_3_4_factorization_field {K : Type*} [Field K] {a q : K} (hq : q ≠ 0) :
    ∀ (n k : ℕ), k ≤ n →
      TauCeti.qPochhammer q q n ≠ 0 → TauCeti.qPochhammer (a * q) q n ≠ 0 →
      QCalculus.littleQJacobiPoly n a (q ^ (-(k : ℤ))) q =
        (littleQJacobiFactorE k q).comp (Polynomial.C q * Polynomial.X) *
          (QCalculus.littleQJacobiPoly (n - k) a (q ^ k) q).comp
            (Polynomial.C (q ^ (-(k : ℤ))) * Polynomial.X) := by
  have hdiag : ∀ (n : ℕ), TauCeti.qPochhammer (a * q) q n ≠ 0 →
      QCalculus.littleQJacobiPoly n a (q ^ (-(n : ℤ))) q =
        (littleQJacobiFactorE n q).comp (Polynomial.C q * Polynomial.X) := by
    intro n haq; ext j
    have hcomp_coeff : ∀ p : K[X],
        (p.comp (Polynomial.C q * Polynomial.X)).coeff j = p.coeff j * q ^ j := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
        rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, h₁, h₂, add_mul]
      | monomial m c =>
        rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul,
          Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
          Finsupp.single_apply, Finsupp.single_apply]
        split_ifs with h <;> [subst h; rw [zero_mul]]; rfl
    rw [QCalculus.coeff_littleQJacobiPoly, hcomp_coeff, littleQJacobiFactorE,
      QCalculus.coeff_phi10Poly]
    split_ifs with hjn
    · have haqj := qPochhammer_ne_zero_of_le hjn haq
      rw [show a * q ^ (-(n : ℤ)) * q ^ (n + 1) = a * q by
        rw [zpow_neg, zpow_natCast, pow_succ]; field_simp [pow_ne_zero n hq]]
      rw [mul_comm (TauCeti.qPochhammer (a * q) q j), mul_div_mul_right _ _ haqj]
    · simp
  intro n
  induction n with
  | zero =>
    intro k hk _ _; have : k = 0 := by omega
    subst this; simp [littleQJacobiFactorE, QCalculus.phi10Poly_def]
  | succ n ih =>
    intro k hk hqn1 haq1
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp [littleQJacobiFactorE, QCalculus.phi10Poly_def]
    · rcases eq_or_lt_of_le hk with rfl | hk_lt
      · simpa [Nat.sub_self, QCalculus.littleQJacobiPoly_zero] using hdiag (n + 1) haq1
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hqn := qPochhammer_ne_zero_of_le (Nat.le_succ n) hqn1
        have haq := qPochhammer_ne_zero_of_le (Nat.le_succ n) haq1
        have hc4 := QCalculus.littleQJacobiPoly_contiguous4 hq haq1 hqn1 (q ^ (-((j + 1 : ℕ) : ℤ)))
        have hqb : q * q ^ (-((j + 1 : ℕ) : ℤ)) = q ^ (-(j : ℤ)) := by
          calc
            q * q ^ (-((j + 1 : ℕ) : ℤ))
                = q ^ (1 : ℤ) * q ^ (-((j + 1 : ℕ) : ℤ)) := by rw [zpow_one]
            _ = q ^ (-(j : ℤ)) := by rw [← zpow_add₀ hq]; congr 1; omega
        rw [hqb, ih j (by omega) hqn haq, ih (j + 1) (by omega) hqn haq] at hc4
        have hEj1 : (littleQJacobiFactorE (j + 1) q).comp (Polynomial.C q * Polynomial.X) =
            (1 - Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) *
              (littleQJacobiFactorE j q).comp (Polynomial.C q * Polynomial.X) := by
          rw [littleQJacobiFactorE_comp_C_q hq (qPochhammer_ne_zero_of_le (by omega) hqn1),
            littleQJacobiFactorE_comp_C_q hq (qPochhammer_ne_zero_of_le (by omega) hqn1),
            Finset.prod_range_succ, mul_comm]
        have hc3 := congrArg
          (fun p : K[X] ↦ p.comp (Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X))
          (QCalculus.littleQJacobiPoly_contiguous3 hq (n - j - 1) a (q ^ (j + 1)))
        simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp,
          Polynomial.comp_assoc, Polynomial.X_comp] at hc3
        have hcomp_q : Polynomial.C q * (Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X) =
            Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X := by
          rw [← mul_assoc, ← Polynomial.C_mul, hqb]
        rw [hcomp_q,
          show q ^ (j + 1) / q = q ^ j by rw [pow_succ, mul_div_cancel_right₀ _ hq],
          show n - j - 1 + 1 = n - j by omega,
          show a * q ^ (j + 1) * q ^ (n - j) = a * q ^ (n + 1) by
            rw [mul_assoc a, ← pow_add, show j + 1 + (n - j) = n + 1 by omega]] at hc3
        rw [show q ^ (-((j + 1 : ℕ) : ℤ)) * q ^ (n + 1) = q ^ (n - j) by
            rw [← zpow_natCast q (n + 1), ← zpow_add₀ hq, ← zpow_natCast q (n - j)]; congr 1; omega,
          show a * q ^ (-((j + 1 : ℕ) : ℤ)) * q ^ (2 * n + 2) =
            a * q ^ (j + 1) * q ^ (2 * (n - j)) by
            rw [mul_assoc a, mul_assoc a, ← zpow_natCast q (2 * n + 2), ← zpow_add₀ hq, ← pow_add,
              ← zpow_natCast q ((j + 1) + 2 * (n - j))]; congr 2; omega,
          show n - (j + 1) = n - j - 1 by omega] at hc4
        have hcomb : Polynomial.C (q ^ (n - j) * (1 - a * q ^ (n + 1))) *
              QCalculus.littleQJacobiPoly (n + 1) a (q ^ (-((j + 1 : ℕ) : ℤ))) q =
            Polynomial.C (q ^ (n - j) * (1 - a * q ^ (n + 1))) *
              ((littleQJacobiFactorE (j + 1) q).comp (Polynomial.C q * Polynomial.X) *
                (QCalculus.littleQJacobiPoly (n - j) a (q ^ (j + 1)) q).comp
                  (Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X)) := by
          rw [hc4]
          calc
            _ = (littleQJacobiFactorE (j + 1) q).comp (Polynomial.C q * Polynomial.X) *
                (Polynomial.C (1 - a * q ^ (j + 1) * q ^ (2 * (n - j))) *
                  (QCalculus.littleQJacobiPoly (n - j) a (q ^ j) q).comp
                    (Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) -
                 Polynomial.C (1 - q ^ (n - j)) *
                  (QCalculus.littleQJacobiPoly (n - j - 1) a (q ^ (j + 1)) q).comp
                    (Polynomial.C (q ^ (-((j + 1 : ℕ) : ℤ))) * Polynomial.X)) := by
                  rw [hEj1]; ring
            _ = _ := by rw [← hc3]; ring
        have h1aqn : 1 - a * q ^ (n + 1) ≠ 0 := by
          have := (TauCeti.qPochhammer_ne_zero_iff.mp haq1) n (Nat.lt_succ_self n)
          rw [mul_assoc, ← pow_succ'] at this; exact sub_ne_zero.mpr this.symm
        rw [show n + 1 - (j + 1) = n - j by omega]
        exact mul_left_cancel₀
          (Polynomial.C_ne_zero.mpr (mul_ne_zero (pow_ne_zero (n - j) hq) h1aqn)) hcomb

/-- **Proposition 3.4, Eq. (27) (`factorization`)**: for $0 < q < 1$, $0 \le k \le n$, and
$a q^{j + 1} \ne 1$ for all $j < n$,
$p_n(x; a, q^{-k} \mid q) = E_k(q x) \, p_{n - k}(q^{-k} x; a, q^k \mid q)$. -/
theorem prop_3_4_factorization {a q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {n k : ℕ}
    (hkn : k ≤ n) (haq : ∀ j < n, a * q ^ (j + 1) ≠ 1) :
    QCalculus.littleQJacobiPoly n a (q ^ (-(k : ℤ))) q =
      (littleQJacobiFactorE k q).comp (Polynomial.C q * Polynomial.X) *
        (QCalculus.littleQJacobiPoly (n - k) a (q ^ k) q).comp
          (Polynomial.C (q ^ (-(k : ℤ))) * Polynomial.X) :=
  prop_3_4_factorization_field hq₀.ne' n k hkn
    (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
    (TauCeti.qPochhammer_ne_zero_iff.mpr fun j hj ↦ by rw [mul_assoc, ← pow_succ']; exact haq j hj)

/-- **Proposition 3.4 (`littleqjacobimultiplicity`, sharp repaired statement)**: for $0 < q < 1$,
$0 < a$, $a q < 1$, and $1 \le k \le n$,
$p_n(x; a, q^{-k} \mid q) \in \overline{\mathbb{P}_n^q}((0, 1])$
(the endpoint $x = 1$ is a root of $E_k(q x)$, so $(0, 1]$ is sharp). -/
theorem prop_3_4_inClosedLogMeshClass {a q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (ha₀ : 0 < a) (ha₁ : a * q < 1) {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : k ≤ n) :
    InClosedLogMeshClass q (Set.Ioc 0 1) n
      (QCalculus.littleQJacobiPoly n a (q ^ (-(k : ℤ))) q) := by
  rw [prop_3_4_factorization hq₀ hq₁ hkn fun j _ ↦ by
    rw [pow_succ', ← mul_assoc]; exact (mul_pow_lt_one hq₀ hq₁ ha₁ j).ne]
  set E := (littleQJacobiFactorE k q).comp (Polynomial.C q * Polynomial.X)
  set Q := (QCalculus.littleQJacobiPoly (n - k) a (q ^ k) q).comp
    (Polynomial.C (q ^ (-(k : ℤ))) * Polynomial.X)
  have hqk_lt : q ^ k * q < 1 := by
    rw [← pow_succ]; exact pow_lt_one₀ hq₀.le hq₁ (by omega)
  have hQ_mesh : InLogMeshClass q (Set.Ioo 0 (q ^ k)) (n - k) Q :=
    inLogMeshClass_comp_C_mul_pos hq₀ (zpow_pos hq₀ _) Set.Ioo_subset_Ioi_self
      Set.Ioo_subset_Ioi_self (fun r hr ↦ by
        rw [zpow_neg, inv_inv, zpow_natCast]
        exact ⟨mul_pos (pow_pos hq₀ k) hr.1, mul_lt_of_lt_one_right (pow_pos hq₀ k) hr.2⟩)
      (thm_3_2_inLogMeshClass hq₀ hq₁ ha₀ ha₁ hqk_lt (n - k))
  set cE : ℝ := ∏ j ∈ Finset.range k, (-(q ^ (-(j : ℤ))))
  have hcE : cE ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
    neg_ne_zero.mpr (zpow_ne_zero _ hq₀.ne')
  set lE : List ℝ := List.ofFn fun i : Fin k ↦ q ^ (k - 1 - i.val)
  have hE_eq_list : E = Polynomial.C cE *
      ((lE : Multiset ℝ).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    have hE_prod : E = Polynomial.C cE *
        ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (q ^ j)) := by
      rw [show E = (littleQJacobiFactorE k q).comp (Polynomial.C q * Polynomial.X) from rfl,
        littleQJacobiFactorE_comp_C_q hq₀.ne' (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le k).ne',
        map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mul_sub, ← Polynomial.C_mul, neg_mul, zpow_neg, zpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero j hq₀.ne')]
      simp only [map_neg, map_one]; ring
    rw [hE_prod, Multiset.map_coe, Multiset.prod_coe,
      show lE.map (fun r ↦ Polynomial.X - Polynomial.C r) =
        List.ofFn (fun i : Fin k ↦ Polynomial.X - Polynomial.C (q ^ (k - 1 - i.val))) by
        simp only [lE, List.map_ofFn]; rfl,
      List.prod_ofFn, Fin.prod_univ_eq_prod_range
        (fun j ↦ Polynomial.X - Polynomial.C (q ^ (k - 1 - j))) k]
    congr 1
    exact (Finset.prod_range_reflect (fun j ↦ Polynomial.X - Polynomial.C (q ^ j)) k).symm
  have hE_ne : E ≠ 0 := by
    rw [hE_eq_list]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hcE) (Multiset.prod_ne_zero fun h ↦ by
      rcases Multiset.mem_map.mp h with ⟨r, _, hr⟩; exact Polynomial.X_sub_C_ne_zero r hr)
  have hE_sp : E.Splits := by
    rw [hE_eq_list]
    exact (Polynomial.Splits.C cE).mul
      (Polynomial.Splits.multisetProd fun p hp ↦ by
        rcases Multiset.mem_map.mp hp with ⟨r, _, rfl⟩; exact Polynomial.Splits.X_sub_C r)
  have hE_roots : E.roots = (lE : Multiset ℝ) := by
    rw [hE_eq_list, Polynomial.roots_C_mul _ hcE, Polynomial.roots_multiset_prod_X_sub_C]
  have hEQ_ne : E * Q ≠ 0 := mul_ne_zero hE_ne hQ_mesh.1.ne_zero
  have hEQ_deg : (E * Q).natDegree = n := by
    rw [Polynomial.natDegree_mul hE_ne hQ_mesh.1.ne_zero, hE_sp.natDegree_eq_card_roots, hE_roots,
      Multiset.coe_card, List.length_ofFn, hQ_mesh.1.natDegree_eq]; omega
  have hsort : sortedRootsAsc (E * Q) = sortedRootsAsc Q ++ lE := by
    refine sortedRootsAsc_eq_of_pairwise_le (List.pairwise_append.mpr ⟨pairwise_le_sortedRootsAsc Q,
      List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
        simp only [lE, List.length_ofFn, List.getElem_ofFn] at hi hj ⊢
        exact pow_right_anti₀ hq₀.le hq₁.le (by omega), fun x hx y hy ↦ by
        rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩
        exact (hQ_mesh.1.root_mem (mem_sortedRootsAsc.mp hx)).2.le.trans
          (pow_right_anti₀ hq₀.le hq₁.le (by omega))⟩) ?_
    rw [Polynomial.roots_mul hEQ_ne, ← Multiset.coe_add, coe_sortedRootsAsc, hE_roots, add_comm]
  rw [inClosedLogMeshClass_Ioi_iff_pairwise hq₀.le Set.Ioc_subset_Ioi_self]
  refine ⟨⟨hEQ_ne, hE_sp.mul hQ_mesh.1.splits, hEQ_deg, fun r hr ↦ ?_⟩, fun j hj ↦ ?_⟩
  · rw [Polynomial.roots_mul hEQ_ne, Multiset.mem_add] at hr
    rcases hr with hrE | hrQ
    · rw [hE_roots] at hrE; rcases List.mem_ofFn.mp hrE with ⟨i, rfl⟩
      exact ⟨pow_pos hq₀ _, pow_le_one₀ hq₀.le hq₁.le⟩
    · have hmem := hQ_mesh.1.root_mem hrQ
      exact ⟨hmem.1, hmem.2.le.trans (pow_le_one₀ hq₀.le hq₁.le)⟩
  · have hlQ : (sortedRootsAsc Q).length = n - k := by
      rw [length_sortedRootsAsc_of_splits hQ_mesh.1.splits, hQ_mesh.1.natDegree_eq]
    have hlE_len : lE.length = k := List.length_ofFn
    simp only [hsort] at hj ⊢; rw [List.length_append, hlQ, hlE_len] at hj
    by_cases hj1 : j + 1 < n - k
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      exact (((inLogMeshClass_Ioi_iff_pairwise hq₀ Set.Ioo_subset_Ioi_self).mp hQ_mesh).2 j
        (by omega)).le
    · by_cases hj2 : j < n - k
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hidx : j + 1 - (sortedRootsAsc Q).length = 0 := by omega
        simp only [hidx, lE, List.getElem_ofFn, Nat.sub_zero]
        have hx_lt : (sortedRootsAsc Q)[j]'(by omega) < q ^ k :=
          (hQ_mesh.1.root_mem (mem_sortedRootsAsc.mp (List.getElem_mem _))).2
        rw [← pow_succ', Nat.sub_add_cancel hk₁]; exact hx_lt.le
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [lE, List.getElem_ofFn]
        rw [show k - 1 - (j - (sortedRootsAsc Q).length) =
          (k - 1 - (j + 1 - (sortedRootsAsc Q).length)) + 1 by omega, pow_succ']

/-- **Proposition 3.5 (`littleqjacobimultiplicity0`, Eq. (28))**: for $0 \le k \le n$, $q \ne 0$,
and $q^{j + 1} \ne 1$ for all $j < n$, the normalized little $q$-Jacobi polynomial factors out
$(q X)^k$ times $p_{n - k}(x; q^k, b \mid q)$. -/
theorem prop_3_5_normalized {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {n k : ℕ}
    (hkn : k ≤ n) (hqn : ∀ j ∈ Finset.range n, q ^ (j + 1) ≠ 1) (b : K) :
    QCalculus.normalizedLittleQJacobiPoly n k b q =
      Polynomial.C ((-1 : K) ^ k * q ^ ((k.choose 2 : ℤ) - (n * k : ℤ)) *
          TauCeti.qPochhammer (b * q ^ (n - k + 1)) q k *
          TauCeti.qPochhammer (q ^ (k + 1)) q (n - k)) *
        (Polynomial.C q * Polynomial.X) ^ k *
        QCalculus.littleQJacobiPoly (n - k) (q ^ k) b q := by
  have hqn_poch : TauCeti.qPochhammer q q n ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun j hj ↦ by
      rw [← pow_succ']; exact hqn j (Finset.mem_range.mpr hj)
  set c : K := (-1 : K) ^ k * q ^ ((k.choose 2 : ℤ) - (n * k : ℤ)) *
    TauCeti.qPochhammer (b * q ^ (n - k + 1)) q k *
    TauCeti.qPochhammer (q ^ (k + 1)) q (n - k)
  rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc (Polynomial.C c), ← Polynomial.C_mul,
    mul_assoc (Polynomial.C (c * q ^ k))]
  ext j
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  by_cases hkj : k ≤ j
  · simp only [hkj, ↓reduceIte]
    obtain ⟨r, rfl⟩ : ∃ r, j = k + r := ⟨j - k, by omega⟩
    rw [Nat.add_sub_cancel_left, QCalculus.coeff_normalizedLittleQJacobiPoly,
      QCalculus.coeff_littleQJacobiPoly]
    by_cases hrn : r ≤ n - k
    · have hkrn : k + r ≤ n := by omega
      simp only [hkrn, hrn, ↓reduceIte]
      have h1 : TauCeti.qPochhammer ((q ^ n)⁻¹) q (k + r) =
          TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer ((q ^ (n - k))⁻¹) q r := by
        rw [TauCeti.qPochhammer_add]; congr 2
        rw [show q ^ n = q ^ (n - k) * q ^ k by rw [← pow_add, Nat.sub_add_cancel hkn]]
        field_simp [pow_ne_zero (n - k) hq, pow_ne_zero k hq]
      have h2 : TauCeti.qPochhammer q q (k + r) =
          TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ (k + 1)) q r := by
        rw [TauCeti.qPochhammer_add, ← pow_succ']
      have h3 : TauCeti.qPochhammer (b * q ^ ((n : ℤ) - k + 1)) q (k + r) =
          TauCeti.qPochhammer (b * q ^ (n - k + 1)) q k *
            TauCeti.qPochhammer (q ^ k * b * q ^ (n - k + 1)) q r := by
        rw [show ((n : ℤ) - k + 1) = ((n - k + 1 : ℕ) : ℤ) by omega, zpow_natCast,
          TauCeti.qPochhammer_add]; congr 2; ring
      have h4 : TauCeti.qPochhammer q q r *
            TauCeti.qPochhammer (q ^ (((k + r : ℕ) : ℤ) - k + 1)) q (n - (k + r)) =
          TauCeti.qPochhammer q q (n - k) := by
        rw [show (((k + r : ℕ) : ℤ) - k + 1) = ((r + 1 : ℕ) : ℤ) by omega, zpow_natCast,
          pow_succ', ← TauCeti.qPochhammer_add, show r + (n - (k + r)) = n - k by omega]
      have h5 : TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ (k + 1)) q (n - k) =
          TauCeti.qPochhammer q q n := by
        rw [pow_succ', ← TauCeti.qPochhammer_add, Nat.add_sub_of_le hkn]
      have hqq_kr := qPochhammer_ne_zero_of_le hkrn hqn_poch
      have hqq_k := qPochhammer_ne_zero_of_le hkn hqn_poch
      have hqq_r := qPochhammer_ne_zero_of_le (by omega : r ≤ n) hqn_poch
      have hqk1_r : TauCeti.qPochhammer (q ^ (k + 1)) q r ≠ 0 := fun h0 ↦
        hqq_kr (by rw [h2, h0, mul_zero])
      have h4' : TauCeti.qPochhammer (q ^ (((k + r : ℕ) : ℤ) - k + 1)) q (n - (k + r)) =
          TauCeti.qPochhammer q q (n - k) / TauCeti.qPochhammer q q r :=
        eq_div_of_mul_eq hqq_r (by rw [mul_comm, h4])
      rw [h1, h2, h3, show q ^ k * q = q ^ (k + 1) by rw [pow_succ], pow_add q k r, h4']
      set A := TauCeti.qPochhammer ((q ^ n)⁻¹) q k
      set B := TauCeti.qPochhammer ((q ^ (n - k))⁻¹) q r
      set C1 := TauCeti.qPochhammer (b * q ^ (n - k + 1)) q k
      set C2 := TauCeti.qPochhammer (q ^ k * b * q ^ (n - k + 1)) q r
      set Dk := TauCeti.qPochhammer q q k
      set Dr := TauCeti.qPochhammer q q r
      set Dkr := TauCeti.qPochhammer (q ^ (k + 1)) q r
      set Dnk := TauCeti.qPochhammer q q (n - k)
      set Dn := TauCeti.qPochhammer q q n
      have h6 : A * Dnk = (-1 : K) ^ k * q ^ ((k.choose 2 : ℤ) - (n * k : ℤ)) * Dn :=
        qPochhammer_inv_pow_mul_self hq hkn
      have h5' : TauCeti.qPochhammer (q ^ (k + 1)) q (n - k) = Dn / Dk :=
        eq_div_of_mul_eq hqq_k (by rw [mul_comm, h5])
      change (A * B / (Dk * Dkr)) * (C1 * C2) * (Dnk / Dr) * (q ^ k * q ^ r) =
        ((-1 : K) ^ k * q ^ ((k.choose 2 : ℤ) - (n * k : ℤ)) * C1 *
          TauCeti.qPochhammer (q ^ (k + 1)) q (n - k) * q ^ k) * (B * C2 / (Dkr * Dr) * q ^ r)
      rw [h5']; field_simp [hqq_k, hqq_r, hqk1_r]
      linear_combination B * C1 * C2 * h6
    · simp [show ¬ k + r ≤ n by omega, hrn]
  · simp only [hkj, ↓reduceIte, mul_zero]
    exact QCalculus.coeff_normalizedLittleQJacobiPoly_eq_zero_of_lt hq hkn (not_le.mp hkj) b

end NonOrthogonalFactorizations

/-! ### Zeros of $q$-Bessel polynomials (Theorem 3.6) -/

section Theorem36

private lemma qBesselPoly_eval_pos_of_nonpos {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb : b < 0) (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    0 < (QCalculus.qBesselPoly n b q).eval x := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (QCalculus.natDegree_qBesselPoly_le n b q))]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      0 ≤ (QCalculus.qBesselPoly n b q).coeff k * x ^ k := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [QCalculus.coeff_qBesselPoly, hkn, ↓reduceIte]
    have hneg_poch : 0 < (-1 : ℝ) ^ k * TauCeti.qPochhammer ((q ^ n)⁻¹) q k := by
      rw [show (-1 : ℝ) ^ k * TauCeti.qPochhammer ((q ^ n)⁻¹) q k =
          ∏ j ∈ Finset.range k, (-1) * (1 - (q ^ n)⁻¹ * q ^ j) by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          TauCeti.qPochhammer_def]]
      refine Finset.prod_pos fun j hj ↦ ?_
      have hjn : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) hkn
      have h1 : 1 < (q ^ n)⁻¹ * q ^ j := (lt_inv_mul_iff₀ (pow_pos hq₀ n)).mpr
        (by rw [mul_one]; exact pow_lt_pow_right_of_lt_one₀ hq₀ hq₁ hjn)
      linarith
    set ck := (TauCeti.qPochhammer ((q ^ n)⁻¹) q k * TauCeti.qPochhammer (b * q ^ n) q k /
      TauCeti.qPochhammer q q k) * q ^ k
    have hck : 0 < (-1 : ℝ) ^ k * ck := by
      rw [show (-1 : ℝ) ^ k * ck =
        (((-1 : ℝ) ^ k * TauCeti.qPochhammer ((q ^ n)⁻¹) q k) *
          TauCeti.qPochhammer (b * q ^ n) q k / TauCeti.qPochhammer q q k) * q ^ k by
        dsimp only [ck]; ring]
      exact mul_pos (div_pos (mul_pos hneg_poch
        (TauCeti.qPochhammer_pos (mul_pow_lt_one hq₀ hq₁ (hb.trans zero_lt_one) n)
          hq₀.le hq₁.le k))
        (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le k)) (pow_pos hq₀ k)
    have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hpow : ck * x ^ k = ((-1 : ℝ) ^ k * ck) * (-x) ^ k := by
      rw [show (-x) ^ k = (-1 : ℝ) ^ k * x ^ k by rw [← mul_pow]; simp]
      linear_combination -(ck * x ^ k) * hsq
    rw [hpow]; exact mul_nonneg hck.le (pow_nonneg (neg_nonneg.mpr hx) k)
  calc
    (0 : ℝ) < 1 := zero_lt_one
    _ = (QCalculus.qBesselPoly n b q).coeff 0 * x ^ 0 := by simp
    _ ≤ ∑ k ∈ Finset.range (n + 1), (QCalculus.qBesselPoly n b q).coeff k * x ^ k :=
      Finset.single_le_sum hterm (Finset.mem_range.mpr (Nat.succ_pos n))

private lemma qBesselPoly_not_eval_zero_pair {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb : b < 0) (n : ℕ) {y : ℝ} (hy : 0 < y)
    (h0 : (QCalculus.qBesselPoly n b q).eval y = 0)
    (h1 : (QCalculus.qBesselPoly n b q).eval (q * y) = 0) : False := by
  set B := QCalculus.qBesselPoly n b q
  have hqn := (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
  have hall : ∀ k : ℕ, B.eval (q ^ k * y) = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | _ | k
      · simpa using h0
      · simpa using h1
      · have hdeq := QCalculus.qBesselPoly_qDiffEq hq₀.ne' hqn b (q ^ (k + 1) * y)
        rw [show q * (q ^ (k + 1) * y) = q ^ (k + 2) * y by rw [← mul_assoc, ← pow_succ'],
          show q⁻¹ * (q ^ (k + 1) * y) = q ^ k * y by
            rw [pow_succ', ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hq₀.ne', one_mul]] at hdeq
        change _ * B.eval (q ^ (k + 1) * y) =
          -b * (q ^ (k + 1) * y) * B.eval (q ^ (k + 2) * y) +
          (1 - q ^ (k + 1) * y) * B.eval (q ^ k * y) at hdeq
        rw [ih (k + 1) (by omega), ih k (by omega), mul_zero, mul_zero, add_zero] at hdeq
        exact (mul_eq_zero.mp hdeq.symm).resolve_left
          (mul_ne_zero (neg_pos.mpr hb).ne' (mul_pos (pow_pos hq₀ (k + 1)) hy).ne')
  let s : Finset ℝ := (Finset.range (n + 1)).image fun k ↦ q ^ k * y
  have hs_card : s.card = n + 1 := by
    rw [Finset.card_image_of_injective _ fun i j hij ↦
      (pow_right_strictAnti₀ hq₀ hq₁).injective (mul_right_cancel₀ hy.ne' hij), Finset.card_range]
  have hs_sub : s ⊆ B.roots.toFinset := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (QCalculus.qBesselPoly_ne_zero n b q)).mpr (hall k))
  have hle : s.card ≤ n := (Finset.card_le_card hs_sub).trans
    ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' B).trans (QCalculus.natDegree_qBesselPoly_le n b q)))
  omega

/-- **Theorem 3.6, Eq. (29) (`eq:Besselrealzeros`)**: for $0 < q < 1$ and $b < 0$, the $q$-Bessel
polynomial satisfies $B_n(x; b \mid q) \in \mathbb{P}_n^q((0, 1))$. -/
theorem thm_3_6_qBessel_inLogMeshClass {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb : b < 0) (n : ℕ) :
    InLogMeshClass q (Set.Ioo 0 1) n (QCalculus.qBesselPoly n b q) := by
  set B := QCalculus.qBesselPoly n b q
  have hP_ev : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      InLogMeshClass q (Set.Ioi 0) n (QCalculus.littleQJacobiPoly n a (b / (q * a)) q) := by
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hq₀)] with a ha
    exact thm_3_2_inLogMeshClass_Ioi hq₀ hq₁ ha.1 (mul_lt_one_of_lt_inv hq₀ ha.2)
      ((mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hb (mul_pos hq₀ ha.1)) hq₀).trans
        zero_lt_one) n
  have hB_pos : ∀ r ∈ B.roots, 0 < r := fun r hr ↦ by
    by_contra hle; push Not at hle
    exact (qBesselPoly_eval_pos_of_nonpos hq₀ hq₁ hb n hle).ne'
      ((Polynomial.mem_roots (QCalculus.qBesselPoly_ne_zero n b q)).mp hr)
  have hB_closed : InClosedLogMeshClass q (Set.Ioi 0) n B :=
    tendsto_nhdsWithin_closedLogMesh hq₀ hP_ev (QCalculus.qBesselPoly_ne_zero n b q)
      (QCalculus.natDegree_qBesselPoly_real hq₀ hq₁ hb n) hB_pos
      fun j _ ↦ QCalculus.tendsto_coeff_littleQJacobiPoly_qBessel hq₀ hq₁ b n j
  have hB_pair := ((inClosedLogMeshClass_Ioi_iff_pairwise hq₀.le Set.Subset.rfl).mp hB_closed).2
  have hB_eval_nonneg : ∀ x : ℝ, 1 < x → 0 ≤ (-1 : ℝ) ^ n * B.eval x := fun x hx ↦ by
    refine ge_of_tendsto ((QCalculus.tendsto_eval_littleQJacobiPoly_qBessel hq₀ hq₁ b n x).const_mul
      ((-1 : ℝ) ^ n)) ?_
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hq₀)] with a ha
    have ha₁ := mul_lt_one_of_lt_inv hq₀ ha.2
    have hba₁ : (b / (q * a)) * q < 1 :=
      (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hb (mul_pos hq₀ ha.1)) hq₀).trans zero_lt_one
    have hp := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha.1 ha₁ hba₁ n
    rw [hp.splits.eval_eq_prod_roots, ← mul_assoc]
    refine mul_nonneg (QCalculus.mul_leadingCoeff_littleQJacobiPoly_pos hq₀ hq₁ (mul_pos ha.1 hq₀)
      ha₁ hba₁ n).le (Multiset.prod_nonneg fun t ht ↦ ?_)
    rcases Multiset.mem_map.mp ht with ⟨r, hr, rfl⟩; linarith [(hp.root_mem hr).2]
  have hB_roots_le : ∀ r ∈ B.roots, r ≤ 1 := by
    cases n with
    | zero => intro r hr; simp [B, QCalculus.qBesselPoly_zero] at hr
    | succ m =>
      have hlen : (sortedRootsAsc B).length = m + 1 := by
        rw [length_sortedRootsAsc_of_splits hB_closed.1.splits, hB_closed.1.natDegree_eq]
      have hmax_le : (sortedRootsAsc B)[m]'(by omega) ≤ 1 := by
        by_contra hgt; push Not at hgt
        set M := (sortedRootsAsc B)[m]'(by omega)
        let L : ℝ := if h : 0 < m then max 1 ((sortedRootsAsc B)[m - 1]'(by omega)) else 1
        have hL_ge : 1 ≤ L := by dsimp only [L]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
        have hL_lt : L < M := by
          dsimp only [L]
          split_ifs with hm
          · refine max_lt hgt ?_
            have hm_eq : m - 1 + 1 = m := by omega
            have h1 : (sortedRootsAsc B)[m - 1]'(by omega) ≤ q * M := by
              simpa only [hm_eq] using hB_pair (m - 1) (by omega)
            exact h1.trans_lt (mul_lt_of_lt_one_left
              (hB_pos M (mem_sortedRootsAsc.mp (List.getElem_mem _))) hq₁)
          · exact hgt
        let x : ℝ := (L + M) / 2
        have hxL : L < x := by dsimp only [x]; linarith
        have hx1 : 1 < x := hL_ge.trans_lt hxL
        have hxM : x < M := by dsimp only [x]; linarith
        have hprod_neg : (-1 : ℝ) ^ (m + 1) * B.eval x < 0 := by
          rw [eval_eq_leadingCoeff_mul_fin_prod hB_closed.1.splits hB_closed.1.natDegree_eq x,
            Fin.prod_univ_castSucc, ← mul_assoc, ← mul_assoc]
          have hfp : 0 < ∏ i : Fin m, (x - (sortedRootsAsc B)[i.val]'(by omega)) := by
            refine Finset.prod_pos fun i _ ↦ ?_
            have hm_pos : 0 < m := Nat.zero_lt_of_lt i.isLt
            have hle_prev : (sortedRootsAsc B)[i.val]'(by omega) ≤ L :=
              (sortedRootsAsc_monotone (by omega) (by omega) (by omega : i.val ≤ m - 1)).trans
                (by simp only [L, hm_pos, ↓reduceDIte]; exact le_max_right _ _)
            linarith
          exact mul_neg_of_pos_of_neg
            (mul_pos (QCalculus.mul_leadingCoeff_qBesselPoly_pos hq₀ hq₁ hb (m + 1)) hfp)
            (sub_neg.mpr hxM)
        linarith [hB_eval_nonneg x hx1]
      intro r hr
      rcases List.getElem_of_mem (mem_sortedRootsAsc.mpr hr) with ⟨i, hi, rfl⟩
      exact (sortedRootsAsc_monotone hi (by omega) (by omega)).trans hmax_le
  have hB_one_ne : B.eval 1 ≠ 0 := by
    intro h1
    have hdeq := QCalculus.qBesselPoly_qDiffEq hq₀.ne'
      (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne' b 1
    change _ * B.eval 1 = -b * 1 * B.eval (q * 1) + (1 - 1) * B.eval (q⁻¹ * 1) at hdeq
    rw [h1, mul_zero, sub_self, zero_mul, add_zero, mul_one] at hdeq
    exact qBesselPoly_not_eval_zero_pair hq₀ hq₁ hb n zero_lt_one h1
      ((mul_eq_zero.mp hdeq.symm).resolve_left (neg_pos.mpr hb).ne')
  rw [inLogMeshClass_Ioi_iff_pairwise hq₀ Set.Ioo_subset_Ioi_self]
  refine ⟨⟨hB_closed.1.ne_zero, hB_closed.1.splits, hB_closed.1.natDegree_eq, fun r hr ↦
      ⟨hB_pos r hr, lt_of_le_of_ne (hB_roots_le r hr) fun heq ↦
        hB_one_ne (heq ▸ (Polynomial.mem_roots hB_closed.1.ne_zero).mp hr)⟩⟩,
    fun j hj ↦ lt_of_le_of_ne (hB_pair j hj) fun heq ↦ ?_⟩
  set y := (sortedRootsAsc B)[j + 1]'hj
  exact qBesselPoly_not_eval_zero_pair hq₀ hq₁ hb n
    (hB_pos y (mem_sortedRootsAsc.mp (List.getElem_mem hj)))
    ((Polynomial.mem_roots hB_closed.1.ne_zero).mp (mem_sortedRootsAsc.mp (List.getElem_mem hj)))
    (by
      rw [← heq]
      exact (Polynomial.mem_roots hB_closed.1.ne_zero).mp
        (mem_sortedRootsAsc.mp (List.getElem_mem (by omega))))

/-- **Theorem 3.6, Eq. (30) (`eq:Besselinterl`)**: for $0 < q < 1$, $b < 0$, and $q^2 \le t < 1$,
$B_n(x; b \mid q) \preccurlyeq B_n(x; t b \mid q)$. -/
theorem thm_3_6_qBessel_weakInterlaces {b q t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb : b < 0) (ht₁ : q ^ 2 ≤ t) (ht₂ : t < 1) (n : ℕ) :
    WeakInterlaces (QCalculus.qBesselPoly n b q) (QCalculus.qBesselPoly n (t * b) q) := by
  have htb : t * b < 0 := mul_neg_of_pos_of_neg ((pow_pos hq₀ 2).trans_le ht₁) hb
  refine tendsto_nhdsWithin_weakInterlaces_both
    (P := fun a ↦ QCalculus.littleQJacobiPoly n a (b / (q * a)) q)
    (Q := fun a ↦ QCalculus.littleQJacobiPoly n a ((t * b) / (q * a)) q) ?_ ?_ ?_
    (QCalculus.qBesselPoly_ne_zero n b q) (QCalculus.natDegree_qBesselPoly_real hq₀ hq₁ hb n)
    (QCalculus.qBesselPoly_ne_zero n (t * b) q) (QCalculus.natDegree_qBesselPoly_real hq₀ hq₁ htb n)
    (fun j _ ↦ QCalculus.tendsto_coeff_littleQJacobiPoly_qBessel hq₀ hq₁ b n j)
    (fun j _ ↦ QCalculus.tendsto_coeff_littleQJacobiPoly_qBessel hq₀ hq₁ (t * b) n j)
  · filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hq₀)] with a ha
    exact QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ (mul_pos ha.1 hq₀)
      (mul_lt_one_of_lt_inv hq₀ ha.2)
      ((mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hb (mul_pos hq₀ ha.1)) hq₀).trans zero_lt_one)
      n
  · filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hq₀)] with a ha
    exact QCalculus.natDegree_littleQJacobiPoly_real hq₀ hq₁ (mul_pos ha.1 hq₀)
      (mul_lt_one_of_lt_inv hq₀ ha.2)
      ((mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos htb (mul_pos hq₀ ha.1)) hq₀).trans zero_lt_one)
      n
  · filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hq₀)] with a ha
    rw [show (t * b) / (q * a) = t * (b / (q * a)) by ring]
    exact cor_3_3_ii hq₀ hq₁ ha.1 (mul_lt_one_of_lt_inv hq₀ ha.2)
      (div_neg_of_neg_of_pos hb (mul_pos hq₀ ha.1)) ht₁ ht₂ n

end Theorem36

end Papers.arxiv_2506_05492
