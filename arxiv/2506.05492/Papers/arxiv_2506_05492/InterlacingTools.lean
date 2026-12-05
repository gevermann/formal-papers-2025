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

public import Papers.arxiv_2506_05492.LogMesh

import Mathlib.Topology.Algebra.Polynomial

/-!
# Lamprecht's $D_q$ Interlacing and Jordaan--Toókos Interlacing

Formalization of Proposition 2.6 (`prop:lmeshinterlaing`) and Lemma 4.1 (`Jordaaninterlacing`)
of Martínez-Finkelshtein, Morales, and Perales (`arXiv:2506.05492`):

1. **Lamprecht's $D_q$ interlacing (Proposition 2.6)**: if $0 < q < 1$, $1 \le n$, and
   $p \in \mathbb{P}_n^q(\mathbb{R}_{>0})$, then $D_q p \in \mathbb{P}_{n-1}^q(\mathbb{R}_{>0})$
   and $p \prec D_q p$ (`prop_2_6_qDeriv`, `prop_2_6_qDeriv_inLogMeshClass`,
   `prop_2_6_qDeriv_strictInterlaces`).
2. **Jordaan--Toókos interlacing (Lemma 4.1)**: interlacing of $g = A p_n + B r_{n-1}$ when
   $p_n \prec r_{n-1}$ on $(a, b)$ and $A, B$ have strict constant sign on $(a, b)$, in both the
   degree-$(n - 1)$ case (`lemma_4_1_deg_pred`) and the degree-$n$ case (`lemma_4_1_deg_eq`,
   `lemma_4_1_deg_eq_const`).

## Source correspondence

- `little_q-jacobi.tex`:
  - Section 2.3: Proposition 2.6 (`prop_2_6_qDeriv_inLogMeshClass`,
    `prop_2_6_qDeriv_strictInterlaces`).
  - Section 4: Lemma 4.1 (`lemma_4_1_deg_pred`, `lemma_4_1_deg_eq`, `lemma_4_1_deg_eq_const`).
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2506_05492

private lemma splits_C_mul_iff' {c : ℝ} (hc : c ≠ 0) {p : ℝ[X]} :
    (Polynomial.C c * p).Splits ↔ p.Splits :=
  ⟨fun h ↦ by
    have h1 := (Polynomial.Splits.C c⁻¹).mul h
    rwa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, one_mul] at h1,
   fun h ↦ (Polynomial.Splits.C c).mul h⟩

private lemma isCoprime_of_splits_no_common_root {f g : ℝ[X]} (hg0 : g ≠ 0)
    (hg_sp : g.Splits) (hno : ∀ z : ℝ, g.eval z = 0 → f.eval z ≠ 0) : IsCoprime f g := by
  have hg_prod : g = Polynomial.C g.leadingCoeff *
      (g.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := hg_sp.eq_prod_roots
  rw [hg_prod]
  refine IsCoprime.mul_right ?_ ?_
  · refine ⟨0, Polynomial.C g.leadingCoeff⁻¹, ?_⟩
    rw [zero_mul, zero_add, ← Polynomial.C_mul,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0), Polynomial.C_1]
  · have haux : ∀ s : Multiset ℝ, (∀ r ∈ s, f.eval r ≠ 0) →
        IsCoprime f (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
      intro s
      refine Multiset.induction_on s (fun _ ↦ by simpa using isCoprime_one_right) fun r s ih h ↦ ?_
      rw [Multiset.map_cons, Multiset.prod_cons]
      refine IsCoprime.mul_right ?_ (ih fun t ht ↦ h t (Multiset.mem_cons_of_mem ht))
      have hfr : f.eval r ≠ 0 := h r (Multiset.mem_cons_self r s)
      have hX : Irreducible (Polynomial.X - Polynomial.C r : ℝ[X]) :=
        Polynomial.irreducible_X_sub_C r
      exact (hX.coprime_iff_not_dvd.mpr fun hdvd ↦ hfr (Polynomial.dvd_iff_isRoot.mp hdvd)).symm
    exact haux g.roots fun r hr ↦ hno r ((Polynomial.mem_roots hg0).mp hr)

private lemma eval_eq_leadingCoeff_mul_fin_prod {p : ℝ[X]} {n : ℕ} (hp : p.Splits)
    (hdeg : p.natDegree = n) (x : ℝ) :
    p.eval x = p.leadingCoeff * ∏ i : Fin n, (x - (sortedRootsAsc p)[i.val]'(by
      rw [length_sortedRootsAsc_of_splits hp, hdeg]; exact i.isLt)) := by
  have hlen : (sortedRootsAsc p).length = n := by
    rw [length_sortedRootsAsc_of_splits hp, hdeg]
  have h1 := hp.eval_eq_prod_roots x
  rw [← coe_sortedRootsAsc, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_getElem] at h1
  rw [h1]; congr 1
  refine Finset.prod_equiv (finCongr (by simp [hlen])) (fun _ ↦ by simp) fun i _ ↦ ?_
  simp

private lemma card_filter_fin_ge (m j : ℕ) :
    (Finset.univ.filter fun i : Fin m ↦ j ≤ i.val).card = m - j := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective,
    show (Finset.univ.filter fun i : Fin m ↦ j ≤ i.val).image Fin.val = Finset.Ico j m by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      exact ⟨fun ⟨i, hi, hx⟩ ↦ hx ▸ ⟨hi, i.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩,
    Nat.card_Ico]

/-! ### Lamprecht's $D_q$ interlacing (Proposition 2.6) -/

section LamprechtQDeriv

private lemma prop_2_6_aux_pos_lead {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ[X]} (hp : InLogMeshClass q (Set.Ioi 0) n p) (hlead : 0 < p.leadingCoeff) :
    InLogMeshClass q (Set.Ioi 0) (n - 1) (QAnalogue.polyQDeriv q p) ∧
      StrictInterlaces p (QAnalogue.polyQDeriv q p) := by
  set dq := QAnalogue.polyQDeriv q p
  have hp_deg : p.natDegree = n := hp.1.natDegree_eq
  have hqn_pos : 0 < QAnalogue.qInt q p.natDegree :=
    QCalculus.qInt_pos hq₀.le (by omega)
  have hdq_deg : dq.natDegree = n - 1 := by
    rw [QCalculus.natDegree_polyQDeriv (by omega) hqn_pos.ne', hp_deg]
  have hdq_lead : 0 < dq.leadingCoeff := by
    rw [QCalculus.leadingCoeff_polyQDeriv (by omega) hqn_pos.ne']
    exact mul_pos hqn_pos hlead
  have hdq_ne : dq ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hdq_lead.ne'
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hdq0 : dq.natDegree = 0 := by omega
    have hdq_sp : dq.Splits := Polynomial.Splits.of_natDegree_eq_zero hdq0
    have hdq_card : dq.roots.card = 0 := by
      rw [← hdq_sp.natDegree_eq_card_roots, hdq0]
    have hdq_roots : dq.roots = 0 := Multiset.card_eq_zero.mp hdq_card
    have hdq_all : HasAllRootsIn (Set.Ioi 0) 0 dq :=
      ⟨hdq_ne, hdq_sp, hdq0, fun r hr ↦ by simp [hdq_roots] at hr⟩
    refine ⟨⟨hdq_all, ?_⟩, hp.1.ne_zero, hdq_ne, hp.1.splits, hdq_sp, Or.inr (by omega),
      fun k _ hkr ↦ by rw [length_sortedRootsAsc, hdq_card] at hkr; omega,
      fun k hkr _ ↦ by rw [length_sortedRootsAsc, hdq_card] at hkr; omega⟩
    have hpos_dq : ∀ r ∈ dq.roots, 0 < r := fun r hr ↦ by simp [hdq_roots] at hr
    rw [logMesh_eq_logMeshPos_of_pos hpos_dq, logMeshPos_eq_zero_of_card_eq_zero hdq_card]
    exact hq₀
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hlen_p : (sortedRootsAsc p).length = m + 2 := by
      rw [length_sortedRootsAsc_of_splits hp.1.splits, hp_deg]
    have hnd_p : p.roots.Nodup := hp.nodup_of_Ioi hq₀ hq₁ Set.Subset.rfl
    have hpair_p := ((inLogMeshClass_Ioi_iff_pairwise hq₀ Set.Subset.rfl).mp hp).2
    have hpos_p : ∀ (j : ℕ) (hj : j < m + 2), 0 < (sortedRootsAsc p)[j]'(by omega) := fun j hj ↦
      hp.1.root_mem (mem_sortedRootsAsc.mp (List.getElem_mem (by omega)))
    have hsign_dq : ∀ (k : ℕ) (hk : k < p.sortedRootsDesc.length),
        0 < (-1 : ℝ) ^ k * dq.eval p.sortedRootsDesc[k] := by
      intro k hk
      have hdp_len : p.sortedRootsDesc.length = m + 2 := by
        rw [Polynomial.length_sortedRootsDesc_of_splits hp.1.splits, hp_deg]
      rw [sortedRootsDesc_getElem_eq_sortedRootsAsc p hk]
      set j := (sortedRootsAsc p).length - 1 - k
      have hj_eq : j = m + 1 - k := by omega
      set r := (sortedRootsAsc p)[j]'(by omega)
      have hr_pos : 0 < r := hpos_p j (by omega)
      have hr_zero : p.eval r = 0 :=
        (Polynomial.mem_roots hp.1.ne_zero).mp (mem_sortedRootsAsc.mp (List.getElem_mem _))
      have hdiff := congrArg (Polynomial.eval r) (QAnalogue.one_sub_mul_X_mul_polyQDeriv q p)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
        QAnalogue.eval_polyQScale, hr_zero, zero_sub] at hdiff
      have hprod_sign : 0 < (-1 : ℝ) ^ (k + 1) * p.eval (q * r) := by
        rw [eval_eq_leadingCoeff_mul_fin_prod hp.1.splits hp_deg (q * r),
          show (-1 : ℝ) ^ (k + 1) * (p.leadingCoeff *
              ∏ i : Fin (m + 2), (q * r - (sortedRootsAsc p)[i.val]'(by omega))) =
            p.leadingCoeff * ∏ i : Fin (m + 2),
              ((if j ≤ i.val then (-1 : ℝ) else 1) *
                (q * r - (sortedRootsAsc p)[i.val]'(by omega))) by
            rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
              Finset.prod_const, card_filter_fin_ge (m + 2) j,
              show m + 2 - j = k + 1 by omega]
            ring]
        refine mul_pos hlead (Finset.prod_pos fun i _ ↦ ?_)
        split_ifs with hji
        · have hle : r ≤ (sortedRootsAsc p)[i.val]'(by omega) :=
            sortedRootsAsc_monotone (by omega) (by omega) hji
          have hqr : q * r < r := mul_lt_of_lt_one_left hr_pos hq₁
          linarith
        · push Not at hji
          have hjm1 : j - 1 + 1 = j := by omega
          have hlt_qr : (sortedRootsAsc p)[j - 1]'(by omega) < q * r := by
            have := hpair_p (j - 1) (by omega)
            simpa only [hjm1] using this
          have hle_i : (sortedRootsAsc p)[i.val]'(by omega) ≤
              (sortedRootsAsc p)[j - 1]'(by omega) :=
            sortedRootsAsc_monotone (by omega) (by omega) (by omega)
          linarith
      have h1q : 0 < 1 - q := sub_pos.mpr hq₁
      have hmul_pos : 0 < ((1 - q) * r) * ((-1 : ℝ) ^ k * dq.eval r) := by
        have heq : ((1 - q) * r) * ((-1 : ℝ) ^ k * dq.eval r) =
            (-1 : ℝ) ^ (k + 1) * p.eval (q * r) := by
          have : (1 - q) * r * dq.eval r = -p.eval (q * r) := by linarith
          calc
            ((1 - q) * r) * ((-1 : ℝ) ^ k * dq.eval r)
                = (-1 : ℝ) ^ k * ((1 - q) * r * dq.eval r) := by ring
            _ = (-1 : ℝ) ^ k * (-p.eval (q * r)) := by rw [this]
            _ = (-1 : ℝ) ^ (k + 1) * p.eval (q * r) := by rw [pow_succ']; ring
        rw [heq]; exact hprod_sign
      exact pos_of_mul_pos_right hmul_pos (mul_nonneg h1q.le hr_pos.le)
    obtain ⟨hdq_pos, hbr⟩ := Polynomial.brandenInterlaces_of_eval_sortedRootsDesc_sign
      ⟨hp.1.splits, hlead⟩ hnd_p hdq_lead (Or.inr (by omega)) hsign_dq
    have hcop : IsCoprime dq p := by
      refine isCoprime_of_splits_no_common_root hp.1.ne_zero hp.1.splits fun z hz hzdq ↦ ?_
      have hz_mem : z ∈ p.sortedRootsDesc :=
        Polynomial.mem_sortedRootsDesc.mpr ((Polynomial.mem_roots hp.1.ne_zero).mpr hz)
      rcases List.getElem_of_mem hz_mem with ⟨k, hk, rfl⟩
      have hpos_k := hsign_dq k hk
      rw [hzdq, mul_zero] at hpos_k
      exact lt_irrefl 0 hpos_k
    have hint : StrictInterlaces p dq :=
      strictInterlaces_of_brandenInterlaces_succ hp.1.ne_zero hdq_ne hbr (by omega) hcop
    have hlen_dq : (sortedRootsAsc dq).length = m + 1 := by
      rw [length_sortedRootsAsc_of_splits hdq_pos.splits, hdq_deg]; omega
    have hroots_dq : ∀ r ∈ dq.roots, 0 < r := by
      intro r hr
      rcases List.getElem_of_mem (mem_sortedRootsAsc.mpr hr) with ⟨k, hk, rfl⟩
      exact lt_trans (hpos_p k (by omega)) (hint.2.2.2.2.2.1 k (by omega) hk)
    refine ⟨?_, hint⟩
    rw [inLogMeshClass_Ioi_iff_pairwise hq₀ Set.Subset.rfl]
    refine ⟨⟨hdq_ne, hdq_pos.splits, hdq_deg, hroots_dq⟩, fun k hk ↦ ?_⟩
    set μ₀ := (sortedRootsAsc dq)[k]'(by omega)
    set μ₁ := (sortedRootsAsc dq)[k + 1]'hk
    set r₁ := (sortedRootsAsc p)[k + 1]'(by omega)
    have hμ₀_lt_r₁ : μ₀ < r₁ := hint.2.2.2.2.2.2 k (by omega) (by omega)
    have hr₁_lt_μ₁ : r₁ < μ₁ := hint.2.2.2.2.2.1 (k + 1) (by omega) hk
    have hμ₁_lt_r₂ : μ₁ < (sortedRootsAsc p)[k + 2]'(by omega) :=
      hint.2.2.2.2.2.2 (k + 1) hk (by omega)
    have hdq_μ₁ : dq.eval μ₁ = 0 :=
      (Polynomial.mem_roots hdq_ne).mp (mem_sortedRootsAsc.mp (List.getElem_mem hk))
    have hdiff_μ₁ := congrArg (Polynomial.eval μ₁) (QAnalogue.one_sub_mul_X_mul_polyQDeriv q p)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
      QAnalogue.eval_polyQScale] at hdiff_μ₁
    have hp_qμ₁ : p.eval (q * μ₁) = p.eval μ₁ := by
      have h0 : (QAnalogue.polyQDeriv q p).eval μ₁ = 0 := hdq_μ₁
      rw [h0, mul_zero] at hdiff_μ₁
      linarith
    have hp_μ₁_sign : 0 < (-1 : ℝ) ^ (m - k) * p.eval μ₁ := by
      rw [eval_eq_leadingCoeff_mul_fin_prod hp.1.splits hp_deg μ₁,
        show (-1 : ℝ) ^ (m - k) * (p.leadingCoeff *
            ∏ i : Fin (m + 2), (μ₁ - (sortedRootsAsc p)[i.val]'(by omega))) =
          p.leadingCoeff * ∏ i : Fin (m + 2),
            ((if k + 2 ≤ i.val then (-1 : ℝ) else 1) *
              (μ₁ - (sortedRootsAsc p)[i.val]'(by omega))) by
          rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
            Finset.prod_const, card_filter_fin_ge (m + 2) (k + 2),
            show m + 2 - (k + 2) = m - k by omega]
          ring]
      refine mul_pos hlead (Finset.prod_pos fun i _ ↦ ?_)
      split_ifs with hik
      · have hle : (sortedRootsAsc p)[k + 2]'(by omega) ≤
            (sortedRootsAsc p)[i.val]'(by omega) :=
          sortedRootsAsc_monotone (by omega) (by omega) hik
        linarith
      · push Not at hik
        have hle : (sortedRootsAsc p)[i.val]'(by omega) ≤ r₁ :=
          sortedRootsAsc_monotone (by omega) (by omega) (by omega)
        linarith
    have hr₀_lt_qμ₁ : (sortedRootsAsc p)[k]'(by omega) < q * μ₁ := by
      have h1 := hpair_p k (by omega)
      have h2 : q * r₁ < q * μ₁ := mul_lt_mul_of_pos_left hr₁_lt_μ₁ hq₀
      linarith
    have hr₁_lt_qμ₁ : r₁ < q * μ₁ := by
      by_contra hle; push Not at hle
      have hp_nonpos : (-1 : ℝ) ^ (m - k) * p.eval (q * μ₁) ≤ 0 := by
        rw [eval_eq_leadingCoeff_mul_fin_prod hp.1.splits hp_deg (q * μ₁),
          show (-1 : ℝ) ^ (m - k) * (p.leadingCoeff *
              ∏ i : Fin (m + 2), (q * μ₁ - (sortedRootsAsc p)[i.val]'(by omega))) =
            -(p.leadingCoeff * ∏ i : Fin (m + 2),
              ((if k + 1 ≤ i.val then (-1 : ℝ) else 1) *
                (q * μ₁ - (sortedRootsAsc p)[i.val]'(by omega)))) by
            rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
              Finset.prod_const, card_filter_fin_ge (m + 2) (k + 1),
              show m + 2 - (k + 1) = m - k + 1 by omega, pow_succ']
            ring]
        refine neg_nonpos.mpr (mul_nonneg hlead.le (Finset.prod_nonneg fun i _ ↦ ?_))
        split_ifs with hik
        · have hle_i : r₁ ≤ (sortedRootsAsc p)[i.val]'(by omega) :=
            sortedRootsAsc_monotone (by omega) (by omega) hik
          linarith
        · push Not at hik
          have hle_i : (sortedRootsAsc p)[i.val]'(by omega) ≤
              (sortedRootsAsc p)[k]'(by omega) :=
            sortedRootsAsc_monotone (by omega) (by omega) (by omega)
          linarith
      linarith [hp_qμ₁ ▸ hp_μ₁_sign]
    exact hμ₀_lt_r₁.trans hr₁_lt_qμ₁

/-- **Proposition 2.6 (`prop:lmeshinterlaing`)**: for $0 < q < 1$, $1 \le n$, and
$p \in \mathbb{P}_n^q(\mathbb{R}_{>0})$, we have $D_q p \in \mathbb{P}_{n-1}^q(\mathbb{R}_{>0})$
and $p \prec D_q p$. -/
theorem prop_2_6_qDeriv {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ[X]} (hp : InLogMeshClass q (Set.Ioi 0) n p) :
    InLogMeshClass q (Set.Ioi 0) (n - 1) (QAnalogue.polyQDeriv q p) ∧
      StrictInterlaces p (QAnalogue.polyQDeriv q p) := by
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp.1.ne_zero
  let c : ℝ := p.leadingCoeff⁻¹
  have hc : c ≠ 0 := inv_ne_zero hlc
  have hp' : InLogMeshClass q (Set.Ioi 0) n (Polynomial.C c * p) :=
    (inLogMeshClass_C_mul hc).mpr hp
  have hlead' : 0 < (Polynomial.C c * p).leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc]
    exact zero_lt_one
  obtain ⟨h1, h2⟩ := prop_2_6_aux_pos_lead hq₀ hq₁ hn hp' hlead'
  have hq_c : QAnalogue.polyQDeriv q (Polynomial.C c * p) =
      Polynomial.C c * QAnalogue.polyQDeriv q p := by
    rw [← Polynomial.smul_eq_C_mul, map_smul, Polynomial.smul_eq_C_mul]
  rw [hq_c] at h1 h2
  have hback : ∀ f : ℝ[X], Polynomial.C c⁻¹ * (Polynomial.C c * f) = f := fun f ↦ by
    rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, one_mul]
  refine ⟨(inLogMeshClass_C_mul hc).mp h1, ?_⟩
  have h3 := (h2.C_mul_left (inv_ne_zero hc)).C_mul_right (inv_ne_zero hc)
  rwa [hback p, hback (QAnalogue.polyQDeriv q p)] at h3

theorem prop_2_6_qDeriv_inLogMeshClass {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ[X]} (hp : InLogMeshClass q (Set.Ioi 0) n p) :
    InLogMeshClass q (Set.Ioi 0) (n - 1) (QAnalogue.polyQDeriv q p) :=
  (prop_2_6_qDeriv hq₀ hq₁ hn hp).1

theorem prop_2_6_qDeriv_strictInterlaces {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ[X]} (hp : InLogMeshClass q (Set.Ioi 0) n p) :
    StrictInterlaces p (QAnalogue.polyQDeriv q p) :=
  (prop_2_6_qDeriv hq₀ hq₁ hn hp).2

end LamprechtQDeriv

/-! ### Jordaan--Toókos interlacing (Lemma 4.1) -/

section JordaanTookos

/-- Strict constant sign of a real polynomial on a set `S`. -/
def HasConstStrictSignOn (P : ℝ[X]) (S : Set ℝ) : Prop :=
  (∀ x ∈ S, 0 < P.eval x) ∨ (∀ x ∈ S, P.eval x < 0)

private lemma eval_sign_at_sortedRootsDesc_of_strictInterlaces {p r : ℝ[X]} {m : ℕ}
    (hp_deg : p.natDegree = m + 1) (hr_deg : r.natDegree = m)
    (hp_lead : 0 < p.leadingCoeff) (hr_lead : 0 < r.leadingCoeff)
    (h : StrictInterlaces p r) :
    (∀ (k : ℕ) (hk : k < r.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ (k + 1) * p.eval r.sortedRootsDesc[k]) ∧
    (∀ (k : ℕ) (hk : k < p.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ k * r.eval p.sortedRootsDesc[k]) := by
  have hlp : (sortedRootsAsc p).length = m + 1 := by
    rw [length_sortedRootsAsc_of_splits h.splits_left, hp_deg]
  have hlr : (sortedRootsAsc r).length = m := by
    rw [length_sortedRootsAsc_of_splits h.splits_right, hr_deg]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hdr_len : r.sortedRootsDesc.length = m := by
      rw [Polynomial.length_sortedRootsDesc_of_splits h.splits_right, hr_deg]
    rw [sortedRootsDesc_getElem_eq_sortedRootsAsc r hk]
    set j := (sortedRootsAsc r).length - 1 - k
    have hj_eq : j = m - 1 - k := by omega
    set μ := (sortedRootsAsc r)[j]'(by omega)
    rw [eval_eq_leadingCoeff_mul_fin_prod h.splits_left hp_deg μ,
      show (-1 : ℝ) ^ (k + 1) * (p.leadingCoeff *
          ∏ i : Fin (m + 1), (μ - (sortedRootsAsc p)[i.val]'(by omega))) =
        p.leadingCoeff * ∏ i : Fin (m + 1),
          ((if j + 1 ≤ i.val then (-1 : ℝ) else 1) *
            (μ - (sortedRootsAsc p)[i.val]'(by omega))) by
        rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.prod_const, card_filter_fin_ge (m + 1) (j + 1),
          show m + 1 - (j + 1) = k + 1 by omega]
        ring]
    refine mul_pos hp_lead (Finset.prod_pos fun i _ ↦ ?_)
    split_ifs with hij
    · have hlt : μ < (sortedRootsAsc p)[j + 1]'(by omega) :=
        h.2.2.2.2.2.2 j (by omega) (by omega)
      have hle : (sortedRootsAsc p)[j + 1]'(by omega) ≤ (sortedRootsAsc p)[i.val]'(by omega) :=
        sortedRootsAsc_monotone (by omega) (by omega) hij
      linarith
    · push Not at hij
      have hlt : (sortedRootsAsc p)[j]'(by omega) < μ :=
        h.2.2.2.2.2.1 j (by omega) (by omega)
      have hle : (sortedRootsAsc p)[i.val]'(by omega) ≤ (sortedRootsAsc p)[j]'(by omega) :=
        sortedRootsAsc_monotone (by omega) (by omega) (by omega)
      linarith
  · have hdp_len : p.sortedRootsDesc.length = m + 1 := by
      rw [Polynomial.length_sortedRootsDesc_of_splits h.splits_left, hp_deg]
    rw [sortedRootsDesc_getElem_eq_sortedRootsAsc p hk]
    set j := (sortedRootsAsc p).length - 1 - k
    have hj_eq : j = m - k := by omega
    set z₀ := (sortedRootsAsc p)[j]'(by omega)
    rw [eval_eq_leadingCoeff_mul_fin_prod h.splits_right hr_deg z₀,
      show (-1 : ℝ) ^ k * (r.leadingCoeff *
          ∏ i : Fin m, (z₀ - (sortedRootsAsc r)[i.val]'(by omega))) =
        r.leadingCoeff * ∏ i : Fin m,
          ((if j ≤ i.val then (-1 : ℝ) else 1) *
            (z₀ - (sortedRootsAsc r)[i.val]'(by omega))) by
        rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
          Finset.prod_const, card_filter_fin_ge m j,
          show m - j = k by omega]
        ring]
    refine mul_pos hr_lead (Finset.prod_pos fun i _ ↦ ?_)
    split_ifs with hij
    · have hlt : z₀ < (sortedRootsAsc r)[j]'(by omega) :=
        h.2.2.2.2.2.1 j (by omega) (by omega)
      have hle : (sortedRootsAsc r)[j]'(by omega) ≤ (sortedRootsAsc r)[i.val]'(by omega) :=
        sortedRootsAsc_monotone (by omega) (by omega) hij
      linarith
    · push Not at hij
      have hjm1 : j - 1 + 1 = j := by omega
      have hlt : (sortedRootsAsc r)[j - 1]'(by omega) < z₀ := by
        have := h.2.2.2.2.2.2 (j - 1) (by omega) (by omega)
        simpa only [hjm1] using this
      have hle : (sortedRootsAsc r)[i.val]'(by omega) ≤ (sortedRootsAsc r)[j - 1]'(by omega) :=
        sortedRootsAsc_monotone (by omega) (by omega) (by omega)
      linarith

private lemma neg_sign_alternation_impossible {m : ℕ} {p' g₁ : ℝ[X]}
    (hp'_sp : p'.Splits) (hp'_nd : p'.roots.Nodup) (hp'_deg : p'.natDegree = m + 1)
    (hg₁_deg : g₁.natDegree = m) (hlead : 0 < g₁.leadingCoeff)
    (hsign_neg : ∀ (k : ℕ) (hk : k < p'.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ k * (-g₁).eval p'.sortedRootsDesc[k]) : False := by
  have hdp_len : p'.sortedRootsDesc.length = m + 1 := by
    rw [Polynomial.length_sortedRootsDesc_of_splits hp'_sp, hp'_deg]
  have hlp : (sortedRootsAsc p').length = m + 1 := by
    rw [length_sortedRootsAsc_of_splits hp'_sp, hp'_deg]
  have hg₁_ne : g₁ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hlead.ne'
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have h0 := hsign_neg 0 (by omega)
    simp only [pow_zero, one_mul, Polynomial.eval_neg] at h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg₁_deg] at hlead h0
    simp only [Polynomial.leadingCoeff_C, Polynomial.eval_C] at hlead h0
    linarith
  · have hroots_in : ∀ (k : ℕ) (hk : k < m),
        ∃ x ∈ Set.Ioo ((sortedRootsAsc p')[k]'(by omega))
          ((sortedRootsAsc p')[k + 1]'(by omega)), g₁.eval x = 0 := by
      intro k hk
      set x₁ := (sortedRootsAsc p')[k]'(by omega)
      set x₂ := (sortedRootsAsc p')[k + 1]'(by omega)
      have hxlt : x₁ < x₂ :=
        sortedRootsAsc_strictMono_of_nodup hp'_nd (by omega) (by omega) (Nat.lt_succ_self k)
      have hs1 := hsign_neg (m - k) (by omega)
      have hs2 := hsign_neg (m - (k + 1)) (by omega)
      rw [sortedRootsDesc_getElem_eq_sortedRootsAsc p' (by omega)] at hs1 hs2
      have hi1 : (sortedRootsAsc p').length - 1 - (m - k) = k := by omega
      have hi2 : (sortedRootsAsc p').length - 1 - (m - (k + 1)) = k + 1 := by omega
      have hs1' : 0 < (-1 : ℝ) ^ (m - k) * (-g₁.eval x₁) := by
        simpa only [hi1, Polynomial.eval_neg] using hs1
      have hs2' : 0 < (-1 : ℝ) ^ (m - (k + 1)) * (-g₁.eval x₂) := by
        simpa only [hi2, Polynomial.eval_neg] using hs2
      have hprod_neg : g₁.eval x₁ * g₁.eval x₂ < 0 := by
        have hm_eq : m - k = (m - (k + 1)) + 1 := by omega
        have hpos_prod := mul_pos hs1' hs2'
        rw [hm_eq, pow_succ'] at hpos_prod
        have hsq : ((-1 : ℝ) ^ (m - (k + 1))) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have halg : (-1 * (-1 : ℝ) ^ (m - (k + 1)) * -g₁.eval x₁) *
            ((-1 : ℝ) ^ (m - (k + 1)) * -g₁.eval x₂) =
            -(((-1 : ℝ) ^ (m - (k + 1))) ^ 2) * (g₁.eval x₁ * g₁.eval x₂) := by ring
        rw [halg, hsq, neg_one_mul] at hpos_prod
        linarith
      have hzero_mem : (0 : ℝ) ∈ Set.Icc (g₁.eval x₁) (g₁.eval x₂) ∨
          (0 : ℝ) ∈ Set.Icc (g₁.eval x₂) (g₁.eval x₁) := by
        rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod_neg.ne) with h1 | h1
        · left; exact ⟨h1.le, (pos_of_mul_neg_right hprod_neg h1.le).le⟩
        · right; exact ⟨(neg_of_mul_neg_right hprod_neg h1.le).le, h1.le⟩
      have hcont : ContinuousOn (fun x ↦ g₁.eval x) (Set.Icc x₁ x₂) :=
        g₁.continuous.continuousOn
      obtain ⟨x, hx_Icc, hgx⟩ : ∃ x ∈ Set.Icc x₁ x₂, g₁.eval x = 0 := by
        rcases hzero_mem with hm | hm
        · exact intermediate_value_Icc hxlt.le hcont hm
        · exact intermediate_value_Icc' hxlt.le hcont hm
      have hx1_ne : x₁ ≠ x := fun heq ↦ by
        rw [← heq] at hgx; rw [hgx] at hs1'; simp at hs1'
      have hx2_ne : x ≠ x₂ := fun heq ↦ by
        rw [heq] at hgx; rw [hgx] at hs2'; simp at hs2'
      exact ⟨x, ⟨lt_of_le_of_ne hx_Icc.1 hx1_ne, lt_of_le_of_ne hx_Icc.2 hx2_ne⟩, hgx⟩
    choose f hf_Ioo hf_zero using hroots_in
    let s_fin : Finset ℝ := (Finset.univ : Finset (Fin m)).image fun k ↦ f k.val k.isLt
    have hcard_s : s_fin.card = m := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij
        by_contra hne
        wlog hlt : i.val < j.val generalizing i j
        · exact this hij.symm (Ne.symm hne) (by omega)
        have h1 := (hf_Ioo i.val i.isLt).2
        have h2 := (hf_Ioo j.val j.isLt).1
        have hle : (sortedRootsAsc p')[i.val + 1]'(by omega) ≤
            (sortedRootsAsc p')[j.val]'(by omega) :=
          sortedRootsAsc_monotone (by omega) (by omega) (by omega)
        change f i.val i.isLt = f j.val j.isLt at hij
        linarith
    have hle_ms : s_fin.val ≤ g₁.roots :=
      Multiset.le_iff_count.mpr fun a ↦ by
        by_cases ha : a ∈ s_fin.val
        · rcases Finset.mem_image.mp (Finset.mem_val.mp ha) with ⟨k, _, rfl⟩
          exact (Multiset.nodup_iff_count_le_one.mp s_fin.nodup _).trans
            (Multiset.one_le_count_iff_mem.mpr
              ((Polynomial.mem_roots hg₁_ne).mpr (hf_zero k.val k.isLt)))
        · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _
    have hcard_eq : g₁.roots.card = g₁.natDegree :=
      le_antisymm (Polynomial.card_roots' g₁)
        (by rw [hg₁_deg, ← hcard_s]; exact Multiset.card_le_card hle_ms)
    have hg₁_sp : g₁.Splits := Polynomial.splits_iff_card_roots.mpr hcard_eq
    have heq_ms : s_fin.val = g₁.roots :=
      Multiset.eq_of_le_of_card_le hle_ms (by rw [hcard_eq, hg₁_deg]; simp [hcard_s])
    have hmax_eq : p'.sortedRootsDesc[0]'(by omega) = (sortedRootsAsc p')[m]'(by omega) := by
      rw [sortedRootsDesc_getElem_eq_sortedRootsAsc p' (by omega)]
      congr 1; omega
    have hall_lt : ∀ r ∈ g₁.roots, r < (sortedRootsAsc p')[m]'(by omega) := by
      intro r hr
      have hr_s : r ∈ s_fin := Finset.mem_val.mp (heq_ms ▸ hr)
      rcases Finset.mem_image.mp hr_s with ⟨k, _, rfl⟩
      have hlt_k : f k.val k.isLt < (sortedRootsAsc p')[k.val + 1]'(by omega) :=
        (hf_Ioo k.val k.isLt).2
      have hle_m : (sortedRootsAsc p')[k.val + 1]'(by omega) ≤
          (sortedRootsAsc p')[m]'(by omega) :=
        sortedRootsAsc_monotone (by omega) (by omega) (by omega)
      linarith
    have heval_pos : 0 < g₁.eval ((sortedRootsAsc p')[m]'(by omega)) := by
      rw [hg₁_sp.eval_eq_prod_roots]
      refine mul_pos hlead (Multiset.prod_pos fun t ht ↦ ?_)
      rcases Multiset.mem_map.mp ht with ⟨r, hr, rfl⟩
      exact sub_pos.mpr (hall_lt r hr)
    have h0 := hsign_neg 0 (by omega)
    simp only [pow_zero, one_mul, Polynomial.eval_neg, hmax_eq] at h0
    linarith

/-- **Lemma 4.1 (`Jordaaninterlacing`, degree $n - 1$ case)**: if $p$ ($\deg = m + 1$) and $r$
($\deg = m$) have all zeros in $(a, b)$ with $p \prec r$, $A, B$ have strict constant sign on
$(a, b)$, and $g = A p + B r$ has degree $m$, then $g$ splits over `ℝ`, $p \prec g$, and either
$g \prec r$ or $r \prec g$. -/
theorem lemma_4_1_deg_pred {a b : ℝ} {m : ℕ} {p r A B g : ℝ[X]}
    (hp : HasAllRootsIn (Set.Ioo a b) (m + 1) p)
    (hr : HasAllRootsIn (Set.Ioo a b) m r)
    (hint : StrictInterlaces p r)
    (hA : HasConstStrictSignOn A (Set.Ioo a b))
    (hB : HasConstStrictSignOn B (Set.Ioo a b))
    (hg_eq : g = A * p + B * r)
    (hg_deg : g.natDegree = m) :
    g ≠ 0 ∧ g.Splits ∧ StrictInterlaces p g ∧ (StrictInterlaces g r ∨ StrictInterlaces r g) := by
  have hp_lc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero
  have hr_lc : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr.ne_zero
  set p' : ℝ[X] := Polynomial.C p.leadingCoeff⁻¹ * p
  set r' : ℝ[X] := Polynomial.C r.leadingCoeff⁻¹ * r
  have hp'_lead : 0 < p'.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hp_lc]
    exact zero_lt_one
  have hr'_lead : 0 < r'.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hr_lc]
    exact zero_lt_one
  have hp'_deg : p'.natDegree = m + 1 := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hp_lc), hp.natDegree_eq]
  have hr'_deg : r'.natDegree = m := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hr_lc), hr.natDegree_eq]
  have hint' : StrictInterlaces p' r' :=
    (hint.C_mul_left (inv_ne_zero hp_lc)).C_mul_right (inv_ne_zero hr_lc)
  have hsigns := eval_sign_at_sortedRootsDesc_of_strictInterlaces hp'_deg hr'_deg
    hp'_lead hr'_lead hint'
  have aux_pos : ∀ (A₁ B₁ g₁ : ℝ[X]),
      HasConstStrictSignOn A₁ (Set.Ioo a b) →
      (∀ x ∈ Set.Ioo a b, 0 < B₁.eval x) →
      g₁ = A₁ * p' + B₁ * r' →
      g₁.natDegree = m →
      0 < g₁.leadingCoeff →
      g₁ ≠ 0 ∧ g₁.Splits ∧ StrictInterlaces p' g₁ ∧
        (StrictInterlaces g₁ r' ∨ StrictInterlaces r' g₁) := by
    intro A₁ B₁ g₁ hA₁ hB₁_pos hg₁_eq hg₁_deg hg₁_lead
    have hg₁_ne : g₁ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hg₁_lead.ne'
    have hsign_p : ∀ (k : ℕ) (hk : k < p'.sortedRootsDesc.length),
        0 < (-1 : ℝ) ^ k * g₁.eval p'.sortedRootsDesc[k] := by
      intro k hk
      set z := p'.sortedRootsDesc[k]
      have hz_mem : z ∈ p.roots := by
        rw [← Polynomial.roots_C_mul p (inv_ne_zero hp_lc)]
        exact Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk)
      have hp'_z : p'.eval z = 0 :=
        (Polynomial.mem_roots hint'.ne_zero_left).mp
          (Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk))
      have hg₁_z : g₁.eval z = B₁.eval z * r'.eval z := by
        rw [hg₁_eq]; simp [hp'_z]
      rw [hg₁_z, mul_left_comm]
      exact mul_pos (hB₁_pos z (hp.root_mem hz_mem)) (hsigns.2 k hk)
    obtain ⟨hg₁_pos, hbr_pg⟩ := Polynomial.brandenInterlaces_of_eval_sortedRootsDesc_sign
      ⟨hint'.splits_left, hp'_lead⟩ hint'.nodup_left hg₁_lead (Or.inr (by omega)) hsign_p
    have hcop_pg : IsCoprime g₁ p' := by
      refine isCoprime_of_splits_no_common_root hint'.ne_zero_left hint'.splits_left
        fun z hzp hzg ↦ ?_
      rcases List.getElem_of_mem (Polynomial.mem_sortedRootsDesc.mpr
        ((Polynomial.mem_roots hint'.ne_zero_left).mpr hzp)) with ⟨k, hk, rfl⟩
      have hpos := hsign_p k hk
      rw [hzg, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hint_pg : StrictInterlaces p' g₁ :=
      strictInterlaces_of_brandenInterlaces_succ hint'.ne_zero_left hg₁_ne hbr_pg
        (by omega) hcop_pg
    have hcop_rg : IsCoprime g₁ r' := by
      refine isCoprime_of_splits_no_common_root hint'.ne_zero_right hint'.splits_right
        fun z hzr hzg ↦ ?_
      have hz_mem : z ∈ r.roots := by
        rw [← Polynomial.roots_C_mul r (inv_ne_zero hr_lc)]
        exact (Polynomial.mem_roots hint'.ne_zero_right).mpr hzr
      have hp'_z_ne : p'.eval z ≠ 0 := by
        rcases List.getElem_of_mem (Polynomial.mem_sortedRootsDesc.mpr
          ((Polynomial.mem_roots hint'.ne_zero_right).mpr hzr)) with ⟨k, hk, rfl⟩
        exact right_ne_zero_of_mul (hsigns.1 k hk).ne'
      have hA₁_ne : A₁.eval z ≠ 0 := by
        rcases hA₁ with h1 | h2
        · exact (h1 z (hr.root_mem hz_mem)).ne'
        · exact (h2 z (hr.root_mem hz_mem)).ne
      have hg₁_z : g₁.eval z = A₁.eval z * p'.eval z := by
        rw [hg₁_eq]; simp [hzr]
      exact mul_ne_zero hA₁_ne hp'_z_ne (hg₁_z ▸ hzg)
    refine ⟨hg₁_ne, hg₁_pos.splits, hint_pg, ?_⟩
    rcases hA₁ with hA₁_pos | hA₁_neg
    · have hsign_r : ∀ (k : ℕ) (hk : k < r'.sortedRootsDesc.length),
          0 < (-1 : ℝ) ^ (k + 1) * g₁.eval r'.sortedRootsDesc[k] := by
        intro k hk
        set z := r'.sortedRootsDesc[k]
        have hz_mem : z ∈ r.roots := by
          rw [← Polynomial.roots_C_mul r (inv_ne_zero hr_lc)]
          exact Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk)
        have hr'_z : r'.eval z = 0 :=
          (Polynomial.mem_roots hint'.ne_zero_right).mp
            (Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk))
        have hg₁_z : g₁.eval z = A₁.eval z * p'.eval z := by
          rw [hg₁_eq]; simp [hr'_z]
        rw [hg₁_z, mul_left_comm]
        exact mul_pos (hA₁_pos z (hr.root_mem hz_mem)) (hsigns.1 k hk)
      obtain ⟨_, hbr_rg⟩ := Polynomial.brandenInterlaces_right_of_eval_sortedRootsDesc_sign
        ⟨hint'.splits_right, hr'_lead⟩ hint'.nodup_right hg₁_lead (Or.inl (by omega)) hsign_r
      exact Or.inr (strictInterlaces_of_brandenInterlaces_eq hint'.ne_zero_right hg₁_ne hbr_rg
        (by omega) hcop_rg.symm)
    · have hsign_r : ∀ (k : ℕ) (hk : k < r'.sortedRootsDesc.length),
          0 < (-1 : ℝ) ^ k * g₁.eval r'.sortedRootsDesc[k] := by
        intro k hk
        set z := r'.sortedRootsDesc[k]
        have hz_mem : z ∈ r.roots := by
          rw [← Polynomial.roots_C_mul r (inv_ne_zero hr_lc)]
          exact Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk)
        have hr'_z : r'.eval z = 0 :=
          (Polynomial.mem_roots hint'.ne_zero_right).mp
            (Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk))
        have hg₁_z : g₁.eval z = A₁.eval z * p'.eval z := by
          rw [hg₁_eq]; simp [hr'_z]
        have h1 := hsigns.1 k hk
        have h2 := hA₁_neg z (hr.root_mem hz_mem)
        rw [hg₁_z]
        calc
          0 < (-A₁.eval z) * ((-1 : ℝ) ^ (k + 1) * p'.eval z) := mul_pos (neg_pos.mpr h2) h1
          _ = (-1 : ℝ) ^ k * (A₁.eval z * p'.eval z) := by rw [pow_succ']; ring
      obtain ⟨_, hbr_gr⟩ := Polynomial.brandenInterlaces_of_eval_sortedRootsDesc_sign
        ⟨hint'.splits_right, hr'_lead⟩ hint'.nodup_right hg₁_lead (Or.inl (by omega)) hsign_r
      exact Or.inl (strictInterlaces_of_brandenInterlaces_eq hg₁_ne hint'.ne_zero_right hbr_gr
        (by omega) hcop_rg)
  have hB_ne : ∀ z ∈ Set.Ioo a b, B.eval z ≠ 0 := by
    intro z hz; rcases hB with h1 | h2
    · exact (h1 z hz).ne'
    · exact (h2 z hz).ne
  have hdp_len : p'.sortedRootsDesc.length = m + 1 := by
    rw [Polynomial.length_sortedRootsDesc_of_splits hint'.splits_left, hp'_deg]
  have hg_ne : g ≠ 0 := by
    intro h0
    set z₀ := p'.sortedRootsDesc[0]'(by omega)
    have hz := congrArg (Polynomial.eval z₀) h0
    rw [Polynomial.eval_zero, hg_eq] at hz
    have hp'_z : p'.eval z₀ = 0 :=
      (Polynomial.mem_roots hint'.ne_zero_left).mp
        (Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem _))
    have hp_z : p.eval z₀ = 0 := by simpa [p', inv_ne_zero hp_lc] using hp'_z
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hp_z, mul_zero, zero_add,
      mul_eq_zero] at hz
    rcases hz with hB0 | hr0
    · have hz_mem : z₀ ∈ p.roots := by
        rw [← Polynomial.roots_C_mul p (inv_ne_zero hp_lc)]
        exact Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem _)
      exact hB_ne z₀ (hp.root_mem hz_mem) hB0
    · have hpos := hsigns.2 0 (by omega)
      have hr'_z : r'.eval z₀ = 0 := by simp [r', hr0]
      rw [hr'_z, mul_zero] at hpos
      exact lt_irrefl 0 hpos
  have hg_lc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  set c : ℝ := |g.leadingCoeff|⁻¹
  have hc : 0 < c := inv_pos.mpr (abs_pos.mpr hg_lc)
  have hcase : ∀ (s : ℝ) (hs : s = 1 ∨ s = -1)
      (hlead : 0 < (Polynomial.C (s * c) * g).leadingCoeff),
      g ≠ 0 ∧ g.Splits ∧ StrictInterlaces p g ∧
        (StrictInterlaces g r ∨ StrictInterlaces r g) := by
    intro s hs hlead
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hsc_ne : s * c ≠ 0 := mul_ne_zero hs_ne hc.ne'
    set g₁ : ℝ[X] := Polynomial.C (s * c) * g
    set A₁ : ℝ[X] := Polynomial.C (s * c * p.leadingCoeff) * A
    set B₁ : ℝ[X] := Polynomial.C (s * c * r.leadingCoeff) * B
    have hg₁_eq : g₁ = A₁ * p' + B₁ * r' := by
      have hp_eq : p = Polynomial.C p.leadingCoeff * p' := by
        rw [show p' = Polynomial.C p.leadingCoeff⁻¹ * p from rfl, ← mul_assoc,
          ← Polynomial.C_mul, mul_inv_cancel₀ hp_lc, Polynomial.C_1, one_mul]
      have hr_eq : r = Polynomial.C r.leadingCoeff * r' := by
        rw [show r' = Polynomial.C r.leadingCoeff⁻¹ * r from rfl, ← mul_assoc,
          ← Polynomial.C_mul, mul_inv_cancel₀ hr_lc, Polynomial.C_1, one_mul]
      simp only [g₁, A₁, B₁, hg_eq, mul_add, Polynomial.C_mul]
      conv_lhs => rw [hp_eq, hr_eq]
      ring
    have hg₁_deg : g₁.natDegree = m := by rw [Polynomial.natDegree_C_mul hsc_ne, hg_deg]
    have hA₁ : HasConstStrictSignOn A₁ (Set.Ioo a b) := by
      have hconst_ne : s * c * p.leadingCoeff ≠ 0 := mul_ne_zero hsc_ne hp_lc
      rcases lt_or_gt_of_ne hconst_ne with hcneg | hcpos
      · rcases hA with h1 | h2
        · exact Or.inr fun x hx ↦ by
            simp only [A₁, Polynomial.eval_mul, Polynomial.eval_C]
            exact mul_neg_of_neg_of_pos hcneg (h1 x hx)
        · exact Or.inl fun x hx ↦ by
            simp only [A₁, Polynomial.eval_mul, Polynomial.eval_C]
            exact mul_pos_of_neg_of_neg hcneg (h2 x hx)
      · rcases hA with h1 | h2
        · exact Or.inl fun x hx ↦ by
            simp only [A₁, Polynomial.eval_mul, Polynomial.eval_C]
            exact mul_pos hcpos (h1 x hx)
        · exact Or.inr fun x hx ↦ by
            simp only [A₁, Polynomial.eval_mul, Polynomial.eval_C]
            exact mul_neg_of_pos_of_neg hcpos (h2 x hx)
    have hB₁_sign : HasConstStrictSignOn B₁ (Set.Ioo a b) := by
      have hconst_ne : s * c * r.leadingCoeff ≠ 0 := mul_ne_zero hsc_ne hr_lc
      rcases lt_or_gt_of_ne hconst_ne with hcneg | hcpos
      · rcases hB with h1 | h2
        · exact Or.inr fun x hx ↦ by
            simp only [B₁, Polynomial.eval_mul, Polynomial.eval_C]
            exact mul_neg_of_neg_of_pos hcneg (h1 x hx)
        · exact Or.inl fun x hx ↦ by
            simp only [B₁, Polynomial.eval_mul, Polynomial.eval_C]
            exact mul_pos_of_neg_of_neg hcneg (h2 x hx)
      · rcases hB with h1 | h2
        · exact Or.inl fun x hx ↦ by
            simp only [B₁, Polynomial.eval_mul, Polynomial.eval_C]
            exact mul_pos hcpos (h1 x hx)
        · exact Or.inr fun x hx ↦ by
            simp only [B₁, Polynomial.eval_mul, Polynomial.eval_C]
            exact mul_neg_of_pos_of_neg hcpos (h2 x hx)
    have hB₁_pos : ∀ x ∈ Set.Ioo a b, 0 < B₁.eval x := by
      rcases hB₁_sign with hpos | hneg
      · exact hpos
      · refine (neg_sign_alternation_impossible hint'.splits_left hint'.nodup_left hp'_deg
          hg₁_deg hlead fun k hk ↦ ?_).elim
        set z := p'.sortedRootsDesc[k]
        have hz_mem : z ∈ p.roots := by
          rw [← Polynomial.roots_C_mul p (inv_ne_zero hp_lc)]
          exact Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk)
        have hp'_z : p'.eval z = 0 :=
          (Polynomial.mem_roots hint'.ne_zero_left).mp
            (Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk))
        have hneg_ev : (-g₁).eval z = (-B₁.eval z) * r'.eval z := by
          rw [Polynomial.eval_neg, hg₁_eq]; simp [hp'_z]
        rw [hneg_ev, mul_left_comm]
        exact mul_pos (neg_pos.mpr (hneg z (hp.root_mem hz_mem))) (hsigns.2 k hk)
    obtain ⟨_, hg₁_sp, hint_pg₁, hgr₁⟩ := aux_pos A₁ B₁ g₁ hA₁ hB₁_pos hg₁_eq hg₁_deg hlead
    have hback_g : Polynomial.C (s * c)⁻¹ * g₁ = g := by
      rw [show g₁ = Polynomial.C (s * c) * g from rfl, ← mul_assoc, ← Polynomial.C_mul,
        inv_mul_cancel₀ hsc_ne, Polynomial.C_1, one_mul]
    have hback_p : Polynomial.C p.leadingCoeff * p' = p := by
      rw [show p' = Polynomial.C p.leadingCoeff⁻¹ * p from rfl, ← mul_assoc, ← Polynomial.C_mul,
        mul_inv_cancel₀ hp_lc, Polynomial.C_1, one_mul]
    have hback_r : Polynomial.C r.leadingCoeff * r' = r := by
      rw [show r' = Polynomial.C r.leadingCoeff⁻¹ * r from rfl, ← mul_assoc, ← Polynomial.C_mul,
        mul_inv_cancel₀ hr_lc, Polynomial.C_1, one_mul]
    refine ⟨hg_ne, (splits_C_mul_iff' hsc_ne).mp hg₁_sp, ?_, ?_⟩
    · rw [← hback_p, ← hback_g]
      exact (hint_pg₁.C_mul_left hp_lc).C_mul_right (inv_ne_zero hsc_ne)
    · rcases hgr₁ with h1 | h2
      · left; rw [← hback_g, ← hback_r]
        exact (h1.C_mul_left (inv_ne_zero hsc_ne)).C_mul_right hr_lc
      · right; rw [← hback_r, ← hback_g]
        exact (h2.C_mul_left hr_lc).C_mul_right (inv_ne_zero hsc_ne)
  rcases lt_or_gt_of_ne hg_lc with hg_neg | hg_pos
  · refine hcase (-1) (Or.inr rfl) ?_
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    have : (-1 : ℝ) * c * g.leadingCoeff = 1 := by
      simp [c, abs_of_neg hg_neg, neg_mul, inv_mul_cancel₀ hg_lc]
    linarith
  · refine hcase 1 (Or.inl rfl) ?_
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    have : (1 : ℝ) * c * g.leadingCoeff = 1 := by
      simp [c, abs_of_pos hg_pos, inv_mul_cancel₀ hg_lc]
    linarith

/-- **Lemma 4.1 (`Jordaaninterlacing`, equal-degree $n$ case, sharp repaired statement)**:
if $p$ ($\deg = m + 1$) and $r$ ($\deg = m$) have all zeros in $(a, b)$ with $p \prec r$,
$A, B$ have strict constant sign on $(a, b)$, $g = A p + B r$ has degree $m + 1$, and
$\mathrm{lc}(g) \mathrm{lc}(p) A(x) > 0$ on $(a, b)$ (automatically satisfied when
$A, B$ are nonzero constants or in every contiguous-relation application in the paper), then $g$
splits over `ℝ`, $g \prec r$, and either $p \prec g$ or $g \prec p$. -/
theorem lemma_4_1_deg_eq {a b : ℝ} {m : ℕ} {p r A B g : ℝ[X]}
    (hp : HasAllRootsIn (Set.Ioo a b) (m + 1) p)
    (hr : HasAllRootsIn (Set.Ioo a b) m r)
    (hint : StrictInterlaces p r)
    (hB : HasConstStrictSignOn B (Set.Ioo a b))
    (hg_eq : g = A * p + B * r)
    (hg_deg : g.natDegree = m + 1)
    (hg_sign : ∀ x ∈ Set.Ioo a b, 0 < g.leadingCoeff * p.leadingCoeff * A.eval x) :
    g ≠ 0 ∧ g.Splits ∧ StrictInterlaces g r ∧ (StrictInterlaces p g ∨ StrictInterlaces g p) := by
  have hp_lc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero
  have hr_lc : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr.ne_zero
  have hg_ne : g ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hg_deg; omega
  have hg_lc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  set p' : ℝ[X] := Polynomial.C p.leadingCoeff⁻¹ * p
  set r' : ℝ[X] := Polynomial.C r.leadingCoeff⁻¹ * r
  set g' : ℝ[X] := Polynomial.C g.leadingCoeff⁻¹ * g
  set A' : ℝ[X] := Polynomial.C (g.leadingCoeff⁻¹ * p.leadingCoeff) * A
  set B' : ℝ[X] := Polynomial.C (g.leadingCoeff⁻¹ * r.leadingCoeff) * B
  have hp'_lead : 0 < p'.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hp_lc]
    exact zero_lt_one
  have hr'_lead : 0 < r'.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hr_lc]
    exact zero_lt_one
  have hg'_lead : 0 < g'.leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hg_lc]
    exact zero_lt_one
  have hg'_ne : g' ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hg'_lead.ne'
  have hp'_deg : p'.natDegree = m + 1 := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hp_lc), hp.natDegree_eq]
  have hr'_deg : r'.natDegree = m := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hr_lc), hr.natDegree_eq]
  have hg'_deg : g'.natDegree = m + 1 := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hg_lc), hg_deg]
  have hg'_eq : g' = A' * p' + B' * r' := by
    have hp_eq : p = Polynomial.C p.leadingCoeff * p' := by
      rw [show p' = Polynomial.C p.leadingCoeff⁻¹ * p from rfl, ← mul_assoc,
        ← Polynomial.C_mul, mul_inv_cancel₀ hp_lc, Polynomial.C_1, one_mul]
    have hr_eq : r = Polynomial.C r.leadingCoeff * r' := by
      rw [show r' = Polynomial.C r.leadingCoeff⁻¹ * r from rfl, ← mul_assoc,
        ← Polynomial.C_mul, mul_inv_cancel₀ hr_lc, Polynomial.C_1, one_mul]
    calc
      g' = Polynomial.C g.leadingCoeff⁻¹ * (A * p + B * r) := by rw [← hg_eq]
      _ = Polynomial.C g.leadingCoeff⁻¹ *
            (A * (Polynomial.C p.leadingCoeff * p') + B * (Polynomial.C r.leadingCoeff * r')) := by
          rw [← hp_eq, ← hr_eq]
      _ = A' * p' + B' * r' := by
          simp only [A', B', Polynomial.C_mul]; ring
  have hint' : StrictInterlaces p' r' :=
    (hint.C_mul_left (inv_ne_zero hp_lc)).C_mul_right (inv_ne_zero hr_lc)
  have hsigns := eval_sign_at_sortedRootsDesc_of_strictInterlaces hp'_deg hr'_deg
    hp'_lead hr'_lead hint'
  have hA'_pos : ∀ x ∈ Set.Ioo a b, 0 < A'.eval x := by
    intro x hx
    simp only [A', Polynomial.eval_mul, Polynomial.eval_C]
    have h1 := hg_sign x hx
    have hsq : 0 < (g.leadingCoeff⁻¹) ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hg_lc)
    have hmul := mul_pos hsq h1
    have halg : (g.leadingCoeff⁻¹) ^ 2 * (g.leadingCoeff * p.leadingCoeff * A.eval x) =
        g.leadingCoeff⁻¹ * p.leadingCoeff * A.eval x := by
      field_simp [hg_lc]
    rwa [halg] at hmul
  have hB'_sign : HasConstStrictSignOn B' (Set.Ioo a b) := by
    have hconst_ne : g.leadingCoeff⁻¹ * r.leadingCoeff ≠ 0 := mul_ne_zero (inv_ne_zero hg_lc) hr_lc
    rcases lt_or_gt_of_ne hconst_ne with hcneg | hcpos
    · rcases hB with h1 | h2
      · exact Or.inr fun x hx ↦ by
          simp only [B', Polynomial.eval_mul, Polynomial.eval_C]
          exact mul_neg_of_neg_of_pos hcneg (h1 x hx)
      · exact Or.inl fun x hx ↦ by
          simp only [B', Polynomial.eval_mul, Polynomial.eval_C]
          exact mul_pos_of_neg_of_neg hcneg (h2 x hx)
    · rcases hB with h1 | h2
      · exact Or.inl fun x hx ↦ by
          simp only [B', Polynomial.eval_mul, Polynomial.eval_C]
          exact mul_pos hcpos (h1 x hx)
      · exact Or.inr fun x hx ↦ by
          simp only [B', Polynomial.eval_mul, Polynomial.eval_C]
          exact mul_neg_of_pos_of_neg hcpos (h2 x hx)
  have hsign_r : ∀ (k : ℕ) (hk : k < r'.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ (k + 1) * g'.eval r'.sortedRootsDesc[k] := by
    intro k hk
    set z := r'.sortedRootsDesc[k]
    have hz_mem : z ∈ r.roots := by
      rw [← Polynomial.roots_C_mul r (inv_ne_zero hr_lc)]
      exact Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk)
    have hr'_z : r'.eval z = 0 :=
      (Polynomial.mem_roots hint'.ne_zero_right).mp
        (Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk))
    have hg'_z : g'.eval z = A'.eval z * p'.eval z := by
      rw [hg'_eq]; simp [hr'_z]
    rw [hg'_z, mul_left_comm]
    exact mul_pos (hA'_pos z (hr.root_mem hz_mem)) (hsigns.1 k hk)
  obtain ⟨hg'_pos, hbr_rg⟩ := Polynomial.brandenInterlaces_right_of_eval_sortedRootsDesc_sign
    ⟨hint'.splits_right, hr'_lead⟩ hint'.nodup_right hg'_lead (Or.inr (by omega)) hsign_r
  have hcop_rg : IsCoprime r' g' := by
    refine (isCoprime_of_splits_no_common_root hint'.ne_zero_right hint'.splits_right
      fun z hzr hzg ↦ ?_).symm
    rcases List.getElem_of_mem (Polynomial.mem_sortedRootsDesc.mpr
      ((Polynomial.mem_roots hint'.ne_zero_right).mpr hzr)) with ⟨k, hk, rfl⟩
    have hpos := hsign_r k hk
    rw [hzg, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hint_gr' : StrictInterlaces g' r' :=
    strictInterlaces_of_brandenInterlaces_succ hg'_ne hint'.ne_zero_right hbr_rg
      (by omega) hcop_rg
  have hcop_gp : IsCoprime g' p' := by
    refine isCoprime_of_splits_no_common_root hint'.ne_zero_left hint'.splits_left
      fun z hzp hzg ↦ ?_
    have hz_mem : z ∈ p.roots := by
      rw [← Polynomial.roots_C_mul p (inv_ne_zero hp_lc)]
      exact (Polynomial.mem_roots hint'.ne_zero_left).mpr hzp
    have hr'_z_ne : r'.eval z ≠ 0 := by
      rcases List.getElem_of_mem (Polynomial.mem_sortedRootsDesc.mpr
        ((Polynomial.mem_roots hint'.ne_zero_left).mpr hzp)) with ⟨k, hk, rfl⟩
      exact right_ne_zero_of_mul (hsigns.2 k hk).ne'
    have hB'_ne : B'.eval z ≠ 0 := by
      rcases hB'_sign with h1 | h2
      · exact (h1 z (hp.root_mem hz_mem)).ne'
      · exact (h2 z (hp.root_mem hz_mem)).ne
    have hg'_z : g'.eval z = B'.eval z * r'.eval z := by
      rw [hg'_eq]; simp [hzp]
    exact mul_ne_zero hB'_ne hr'_z_ne (hg'_z ▸ hzg)
  have hgp' : StrictInterlaces p' g' ∨ StrictInterlaces g' p' := by
    rcases hB'_sign with hB'_pos | hB'_neg
    · have hsign_p : ∀ (k : ℕ) (hk : k < p'.sortedRootsDesc.length),
          0 < (-1 : ℝ) ^ k * g'.eval p'.sortedRootsDesc[k] := by
        intro k hk
        set z := p'.sortedRootsDesc[k]
        have hz_mem : z ∈ p.roots := by
          rw [← Polynomial.roots_C_mul p (inv_ne_zero hp_lc)]
          exact Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk)
        have hp'_z : p'.eval z = 0 :=
          (Polynomial.mem_roots hint'.ne_zero_left).mp
            (Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk))
        have hg'_z : g'.eval z = B'.eval z * r'.eval z := by
          rw [hg'_eq]; simp [hp'_z]
        rw [hg'_z, mul_left_comm]
        exact mul_pos (hB'_pos z (hp.root_mem hz_mem)) (hsigns.2 k hk)
      obtain ⟨_, hbr_gp⟩ := Polynomial.brandenInterlaces_of_eval_sortedRootsDesc_sign
        ⟨hint'.splits_left, hp'_lead⟩ hint'.nodup_left hg'_lead (Or.inl (by omega)) hsign_p
      exact Or.inr (strictInterlaces_of_brandenInterlaces_eq hg'_ne hint'.ne_zero_left hbr_gp
        (by omega) hcop_gp)
    · have hsign_p : ∀ (k : ℕ) (hk : k < p'.sortedRootsDesc.length),
          0 < (-1 : ℝ) ^ (k + 1) * g'.eval p'.sortedRootsDesc[k] := by
        intro k hk
        set z := p'.sortedRootsDesc[k]
        have hz_mem : z ∈ p.roots := by
          rw [← Polynomial.roots_C_mul p (inv_ne_zero hp_lc)]
          exact Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk)
        have hp'_z : p'.eval z = 0 :=
          (Polynomial.mem_roots hint'.ne_zero_left).mp
            (Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk))
        have hg'_z : g'.eval z = B'.eval z * r'.eval z := by
          rw [hg'_eq]; simp [hp'_z]
        have h1 := hsigns.2 k hk
        have h2 := hB'_neg z (hp.root_mem hz_mem)
        rw [hg'_z]
        calc
          0 < (-B'.eval z) * ((-1 : ℝ) ^ k * r'.eval z) := mul_pos (neg_pos.mpr h2) h1
          _ = (-1 : ℝ) ^ (k + 1) * (B'.eval z * r'.eval z) := by rw [pow_succ']; ring
      obtain ⟨_, hbr_pg⟩ := Polynomial.brandenInterlaces_right_of_eval_sortedRootsDesc_sign
        ⟨hint'.splits_left, hp'_lead⟩ hint'.nodup_left hg'_lead (Or.inl (by omega)) hsign_p
      exact Or.inl (strictInterlaces_of_brandenInterlaces_eq hint'.ne_zero_left hg'_ne hbr_pg
        (by omega) hcop_gp.symm)
  have hback_g : Polynomial.C g.leadingCoeff * g' = g := by
    rw [show g' = Polynomial.C g.leadingCoeff⁻¹ * g from rfl, ← mul_assoc, ← Polynomial.C_mul,
      mul_inv_cancel₀ hg_lc, Polynomial.C_1, one_mul]
  have hback_p : Polynomial.C p.leadingCoeff * p' = p := by
    rw [show p' = Polynomial.C p.leadingCoeff⁻¹ * p from rfl, ← mul_assoc, ← Polynomial.C_mul,
      mul_inv_cancel₀ hp_lc, Polynomial.C_1, one_mul]
  have hback_r : Polynomial.C r.leadingCoeff * r' = r := by
    rw [show r' = Polynomial.C r.leadingCoeff⁻¹ * r from rfl, ← mul_assoc, ← Polynomial.C_mul,
      mul_inv_cancel₀ hr_lc, Polynomial.C_1, one_mul]
  refine ⟨hg_ne, (splits_C_mul_iff' (inv_ne_zero hg_lc)).mp hg'_pos.splits, ?_, ?_⟩
  · rw [← hback_g, ← hback_r]
    exact (hint_gr'.C_mul_left hg_lc).C_mul_right hr_lc
  · rcases hgp' with h1 | h2
    · left; rw [← hback_p, ← hback_g]
      exact (h1.C_mul_left hp_lc).C_mul_right hg_lc
    · right; rw [← hback_g, ← hback_p]
      exact (h2.C_mul_left hg_lc).C_mul_right hp_lc

/-- Constant-coefficient specialization of Lemma 4.1 (`deg g = m + 1`), where
$\mathrm{lc}(g) = \alpha \mathrm{lc}(p)$ makes the leading-sign condition automatic. -/
theorem lemma_4_1_deg_eq_const {a b : ℝ} {m : ℕ} {p r : ℝ[X]} {α β : ℝ}
    (hp : HasAllRootsIn (Set.Ioo a b) (m + 1) p)
    (hr : HasAllRootsIn (Set.Ioo a b) m r)
    (hint : StrictInterlaces p r) (hα : α ≠ 0) (hβ : β ≠ 0) :
    let g := Polynomial.C α * p + Polynomial.C β * r
    g ≠ 0 ∧ g.Splits ∧ StrictInterlaces g r ∧ (StrictInterlaces p g ∨ StrictInterlaces g p) := by
  intro g
  have hdeg_p : (Polynomial.C α * p).natDegree = m + 1 := by
    rw [Polynomial.natDegree_C_mul hα, hp.natDegree_eq]
  have hdeg_r : (Polynomial.C β * r).natDegree = m := by
    rw [Polynomial.natDegree_C_mul hβ, hr.natDegree_eq]
  have hlt_deg : (Polynomial.C β * r).natDegree < (Polynomial.C α * p).natDegree := by omega
  have hg_deg : g.natDegree = m + 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt_deg, hdeg_p]
  have hg_lc : g.leadingCoeff = α * p.leadingCoeff := by
    rw [show g = Polynomial.C β * r + Polynomial.C α * p from add_comm _ _,
      Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt_deg),
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  have hB : HasConstStrictSignOn (Polynomial.C β) (Set.Ioo a b) := by
    rcases lt_or_gt_of_ne hβ with h | h
    · exact Or.inr fun _ _ ↦ by simpa using h
    · exact Or.inl fun _ _ ↦ by simpa using h
  refine lemma_4_1_deg_eq hp hr hint hB rfl hg_deg fun _ _ ↦ ?_
  rw [hg_lc, Polynomial.eval_C]
  have hprod : α * p.leadingCoeff * p.leadingCoeff * α = (α * p.leadingCoeff) ^ 2 := by ring
  rw [hprod]
  exact sq_pos_of_ne_zero (mul_ne_zero hα (Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero))

end JordaanTookos

end Papers.arxiv_2506_05492
