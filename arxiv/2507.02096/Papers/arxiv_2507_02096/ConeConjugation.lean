module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.BlockBandgap

import Mathlib.Topology.Connected.PathConnected

/-!
# Projective Cone Conjugation for Hyperbolic Propagation Matrices

Projective chart conjugation of hyperbolic $\mathrm{SL}(2, \mathbb{R})$ propagation matrices
sharing a connected sink component away from all sources into positive $\mathrm{SL}(2, \mathbb{R})$
matrices up to sign, supporting Section 4.1 of Ammari, Barandun,
Thalhammer, and Uhlmann, *Competing edge and bulk localisation in non-reciprocal disordered
systems* (`arXiv:2507.02096v2`).

## Main declarations

- `sinkFixedPoint_same_connectedComponent_iff`: equivalence between source-avoiding connected sink
  containment and equality of all `connectedComponentIn` equivalence classes on
  $\mathbb{R}\mathbb{P}^1 \setminus S$.
- `exists_conj_pos_sl_of_sink_connected`: simultaneous projective conjugation of a finite family
  of hyperbolic propagation matrices sharing a source-avoiding connected sink component into
  strictly positive $\mathrm{SL}(2, \mathbb{R})$ matrices up to sign.

## Source correspondence

- Projective source-sink alignment condition and positive cone conjugation supporting
  `\label{thm:saxonhutner}`: Section 4.1 (`main.tex:486-496`).
-/

public section

noncomputable section

open scoped BigOperators Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2507_02096

/-! ### Nonreciprocal Saxon--Hutner Theorem -/

/-- Equivalence between existence of a connected subset of $\mathbb{R}\mathbb{P}^1 \setminus S$
containing all sink fixed points and equality of all `connectedComponentIn Sᶜ` components. -/
theorem sinkFixedPoint_same_connectedComponent_iff {D : ℕ} (hD : 0 < D)
    (blocks : Fin D → ResonatorBlock) (lambda : ℝ) (hgap : SharedBandgap blocks lambda) :
    (∃ C : Set (ℙ ℝ (Fin 2 → ℝ)),
        IsConnected C ∧
          C ⊆ (Set.range fun d : Fin D ↦ sourceFixedPoint (blocks d) lambda (hgap d))ᶜ ∧
          ∀ d : Fin D, sinkFixedPoint (blocks d) lambda (hgap d) ∈ C) ↔
      (∀ d : Fin D,
          sinkFixedPoint (blocks d) lambda (hgap d) ∈
            (Set.range fun d' : Fin D ↦ sourceFixedPoint (blocks d') lambda (hgap d'))ᶜ) ∧
        ∀ d₁ d₂ : Fin D,
          connectedComponentIn
              (Set.range fun d' : Fin D ↦ sourceFixedPoint (blocks d') lambda (hgap d'))ᶜ
              (sinkFixedPoint (blocks d₁) lambda (hgap d₁)) =
            connectedComponentIn
              (Set.range fun d' : Fin D ↦ sourceFixedPoint (blocks d') lambda (hgap d'))ᶜ
              (sinkFixedPoint (blocks d₂) lambda (hgap d₂)) := by
  set F : Set (ℙ ℝ (Fin 2 → ℝ)) :=
    (Set.range fun d' : Fin D ↦ sourceFixedPoint (blocks d') lambda (hgap d'))ᶜ
  let d0 : Fin D := ⟨0, hD⟩
  constructor
  · rintro ⟨C, hC, hCF, hu⟩
    have hsub : ∀ d : Fin D,
        C ⊆ connectedComponentIn F (sinkFixedPoint (blocks d) lambda (hgap d)) :=
      fun d ↦ hC.isPreconnected.subset_connectedComponentIn (hu d) hCF
    exact ⟨fun d ↦ hCF (hu d), fun d₁ d₂ ↦ connectedComponentIn_eq (hsub d₁ (hu d₂))⟩
  · rintro ⟨hmem, hcomp⟩
    refine ⟨connectedComponentIn F (sinkFixedPoint (blocks d0) lambda (hgap d0)),
      ⟨⟨_, mem_connectedComponentIn (hmem d0)⟩, isPreconnected_connectedComponentIn⟩,
      connectedComponentIn_subset F _, fun d ↦ ?_⟩
    rw [← hcomp d d0]
    exact mem_connectedComponentIn (hmem d)

private lemma mulVec_ne_zero_of_det_ne_zero {G : Matrix (Fin 2) (Fin 2) ℝ} (hdet : G.det ≠ 0)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    G.mulVec v ≠ 0 := by
  have hunit : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr (IsUnit.mk0 _ hdet)
  exact fun h0 ↦ hv (Matrix.mulVec_injective_of_isUnit hunit (by rw [h0, Matrix.mulVec_zero]))

private def chartMap (G : Matrix (Fin 2) (Fin 2) ℝ) (hdet : G.det ≠ 0) (x : ℝ) :
    ℙ ℝ (Fin 2 → ℝ) :=
  Projectivization.mk ℝ (G.mulVec ![x, 1])
    (mulVec_ne_zero_of_det_ne_zero hdet (fun h ↦ by simpa using congrFun h 1))

private lemma exists_chartMap_eq_of_ne_pole (G : Matrix (Fin 2) (Fin 2) ℝ) (hdet : G.det ≠ 0)
    {p : ℙ ℝ (Fin 2 → ℝ)}
    (hp : p ≠ Projectivization.mk ℝ (G.mulVec ![1, 0])
      (mulVec_ne_zero_of_det_ne_zero hdet (fun h ↦ by simpa using congrFun h 0))) :
    ∃ x : ℝ, chartMap G hdet x = p := by
  have hunitdet : IsUnit G.det := IsUnit.mk0 _ hdet
  induction p using Projectivization.ind with | h w hw =>
  let u := G⁻¹.mulVec w
  have hGu : G.mulVec u = w := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hunitdet, Matrix.one_mulVec]
  have hu_ne : u ≠ 0 := fun hu0 ↦ hw (by rw [← hGu, hu0, Matrix.mulVec_zero])
  have hu1_ne : u 1 ≠ 0 := by
    intro hu1
    have hu0_ne : u 0 ≠ 0 := fun hu0 ↦ hu_ne (by ext i; fin_cases i <;> assumption)
    apply hp
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨u 0, ?_⟩
    rw [← Matrix.mulVec_smul, ← hGu]
    congr 1; ext i; fin_cases i <;> simp [hu1]
  refine ⟨u 0 / u 1, ?_⟩
  dsimp [chartMap]
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨(u 1)⁻¹, ?_⟩
  rw [← hGu, ← Matrix.mulVec_smul]
  congr 1; ext i; fin_cases i
  · simp [div_eq_mul_inv, mul_comm]
  · simp [inv_mul_cancel₀ hu1_ne]

private lemma isConnected_preimage_chartMap (G : Matrix (Fin 2) (Fin 2) ℝ) (hdet : G.det ≠ 0)
    {C : Set (ℙ ℝ (Fin 2 → ℝ))} (hC : IsConnected C)
    (hpole : Projectivization.mk ℝ (G.mulVec ![1, 0])
      (mulVec_ne_zero_of_det_ne_zero hdet (fun h ↦ by simpa using congrFun h 0)) ∉ C) :
    IsConnected (chartMap G hdet ⁻¹' C) := by
  have hunitdet : IsUnit G.det := IsUnit.mk0 _ hdet
  set pole := Projectivization.mk ℝ (G.mulVec ![1, 0])
    (mulVec_ne_zero_of_det_ne_zero hdet (fun h ↦ by simpa using congrFun h 0))
  obtain ⟨p0, hp0⟩ := hC.nonempty
  obtain ⟨x0, hx0⟩ := exists_chartMap_eq_of_ne_pole G hdet
    (fun (heq : p0 = pole) ↦ hpole (heq ▸ hp0))
  refine ⟨⟨x0, by simpa [hx0] using hp0⟩, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hsub hUV
  let liftSet (W : Set ℝ) : Set (ℙ ℝ (Fin 2 → ℝ)) :=
    Projectivization.mk' ℝ ''
      {v : {v : Fin 2 → ℝ // v ≠ 0} | (G⁻¹.mulVec v.1) 1 ≠ 0 ∧
        (G⁻¹.mulVec v.1) 0 / (G⁻¹.mulVec v.1) 1 ∈ W}
  have hopen_lift : ∀ W : Set ℝ, IsOpen W → IsOpen (liftSet W) := by
    intro W hW
    rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage]
    have hsat : Projectivization.mk' ℝ ⁻¹' liftSet W =
        {v : {v : Fin 2 → ℝ // v ≠ 0} | (G⁻¹.mulVec v.1) 1 ≠ 0 ∧
          (G⁻¹.mulVec v.1) 0 / (G⁻¹.mulVec v.1) 1 ∈ W} := by
      ext v
      simp only [liftSet, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, ⟨hw1, hwW⟩, hmk⟩
        have hmk' : Projectivization.mk ℝ w.1 w.2 = Projectivization.mk ℝ v.1 v.2 := hmk
        rw [Projectivization.mk_eq_mk_iff'] at hmk'
        obtain ⟨c, hc⟩ := hmk'
        have hc_ne : c ≠ 0 := by rintro rfl; simp at hc; exact w.2 hc.symm
        have hmul : G⁻¹.mulVec w.1 = c • G⁻¹.mulVec v.1 := by rw [← hc, Matrix.mulVec_smul]
        have hv1 : (G⁻¹.mulVec v.1) 1 ≠ 0 := by
          intro hv1_0
          apply hw1
          rw [hmul, Pi.smul_apply, hv1_0, smul_zero]
        refine ⟨hv1, ?_⟩
        rw [hmul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_div_mul_left _ _ hc_ne] at hwW
        exact hwW
      · exact fun hv ↦ ⟨v, hv, rfl⟩
    rw [hsat]
    have hv0 : Continuous (fun v : {v : Fin 2 → ℝ // v ≠ 0} ↦ v.1 0) :=
      (continuous_apply 0).comp continuous_subtype_val
    have hv1 : Continuous (fun v : {v : Fin 2 → ℝ // v ≠ 0} ↦ v.1 1) :=
      (continuous_apply 1).comp continuous_subtype_val
    have hlin0 : Continuous (fun v : {v : Fin 2 → ℝ // v ≠ 0} ↦ (G⁻¹.mulVec v.1) 0) := by
      have heq : (fun v : {v : Fin 2 → ℝ // v ≠ 0} ↦ (G⁻¹.mulVec v.1) 0) =
          fun v ↦ G⁻¹ 0 0 * v.1 0 + G⁻¹ 0 1 * v.1 1 := by
        ext v; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq]
      exact (continuous_const.mul hv0).add (continuous_const.mul hv1)
    have hlin1 : Continuous (fun v : {v : Fin 2 → ℝ // v ≠ 0} ↦ (G⁻¹.mulVec v.1) 1) := by
      have heq : (fun v : {v : Fin 2 → ℝ // v ≠ 0} ↦ (G⁻¹.mulVec v.1) 1) =
          fun v ↦ G⁻¹ 1 0 * v.1 0 + G⁻¹ 1 1 * v.1 1 := by
        ext v; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq]
      exact (continuous_const.mul hv0).add (continuous_const.mul hv1)
    have hdom : IsOpen {v : {v : Fin 2 → ℝ // v ≠ 0} | (G⁻¹.mulVec v.1) 1 ≠ 0} :=
      isOpen_compl_singleton.preimage hlin1
    exact (hlin0.continuousOn.div hlin1.continuousOn fun _ hv ↦ hv).isOpen_inter_preimage hdom hW
  have hchart_mem : ∀ (W : Set ℝ) (x : ℝ), chartMap G hdet x ∈ liftSet W ↔ x ∈ W := by
    intro W x
    have hinv : G⁻¹.mulVec (G.mulVec ![x, 1]) = ![x, 1] := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hunitdet, Matrix.one_mulVec]
    constructor
    · rintro ⟨w, ⟨hw1, hwW⟩, hmk⟩
      have hmk' : Projectivization.mk ℝ w.1 w.2 = chartMap G hdet x := hmk
      dsimp [chartMap] at hmk'
      rw [Projectivization.mk_eq_mk_iff'] at hmk'
      obtain ⟨c, hc⟩ := hmk'
      have hc_ne : c ≠ 0 := by rintro rfl; simp at hc; exact w.2 hc.symm
      have hmul : G⁻¹.mulVec w.1 = c • ![x, 1] := by rw [← hc, Matrix.mulVec_smul, hinv]
      simp only [hmul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one, mul_div_cancel_left₀ _ hc_ne] at hwW
      exact hwW
    · intro hxW
      refine ⟨⟨G.mulVec ![x, 1],
        mulVec_ne_zero_of_det_ne_zero hdet (fun h ↦ by simpa using congrFun h 1)⟩, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, hinv]
      simpa using hxW
  have hC_sub : C ⊆ liftSet U ∪ liftSet V := by
    intro p hpC
    obtain ⟨x, hx⟩ := exists_chartMap_eq_of_ne_pole G hdet
      (fun (heq : p = pole) ↦ hpole (heq ▸ hpC))
    rw [← hx] at hpC ⊢
    rcases hsub hpC with hxU | hxV
    · exact Or.inl ((hchart_mem U x).mpr hxU)
    · exact Or.inr ((hchart_mem V x).mpr hxV)
  have hC_disj : C ∩ (liftSet U ∩ liftSet V) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro p ⟨hpC, hpU, hpV⟩
    obtain ⟨x, hx⟩ := exists_chartMap_eq_of_ne_pole G hdet
      (fun (heq : p = pole) ↦ hpole (heq ▸ hpC))
    rw [← hx] at hpC hpU hpV
    exact Set.eq_empty_iff_forall_notMem.mp hUV x
      ⟨hpC, (hchart_mem U x).mp hpU, (hchart_mem V x).mp hpV⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp hC.isPreconnected (liftSet U) (liftSet V)
      (hopen_lift U hU) (hopen_lift V hV) hC_sub hC_disj with hCU | hCV
  · exact Or.inl fun x hx ↦ (hchart_mem U x).mp (hCU hx)
  · exact Or.inr fun x hx ↦ (hchart_mem V x).mp (hCV hx)

private lemma pos_entries_pole_case {M' B : Matrix (Fin 2) (Fin 2) ℝ}
    {mu u alpha beta : ℝ} (hba : 0 < beta - alpha) (hmu_pos : 0 < mu)
    (hmu_diff : 0 < mu - mu⁻¹) (hua : 0 < u - alpha) (hub : 0 < beta - u)
    (hB_eq : B = ((1 / (beta - alpha)) • Matrix.of ![![1, -alpha], ![-1, beta]]) * M' *
      Matrix.of ![![beta, alpha], ![1, 1]])
    (hsmul_u : M'.mulVec ![u, 1] = mu • ![u, 1])
    (hsmul_inf : M'.mulVec ![1, 0] = mu⁻¹ • ![1, 0]) :
    ∀ i j : Fin 2, 0 < B i j := by
  have hM_form : M' = Matrix.of ![![mu⁻¹, (mu - mu⁻¹) * u], ![0, mu]] := by
    have hcu : M'.mulVec ![0, 1] = M'.mulVec (![u, 1] - u • ![1, 0]) := by
      congr 1; ext i; fin_cases i <;> simp
    rw [Matrix.mulVec_sub, hsmul_u, Matrix.mulVec_smul, hsmul_inf, smul_smul] at hcu
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h00 := congrFun hsmul_inf 0
    have h10 := congrFun hsmul_inf 1
    have h01 := congrFun hcu 0
    have h11 := congrFun hcu 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h00 h10 h01 h11
    exact ⟨⟨h00, by linarith⟩, h10, by linarith⟩
  have hB_entries : B = (1 / (beta - alpha)) •
      Matrix.of ![![mu * (u - alpha) + mu⁻¹ * (beta - u), (mu - mu⁻¹) * (u - alpha)],
                  ![(mu - mu⁻¹) * (beta - u), mu * (beta - u) + mu⁻¹ * (u - alpha)]] := by
    rw [hB_eq, hM_form, ← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, Matrix.smul_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩
  intro i j
  rw [hB_entries]
  fin_cases i <;> fin_cases j
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Fin.zero_eta, Fin.isValue,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, smul_eq_mul]
    positivity
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, smul_eq_mul]
    positivity
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Fin.mk_one, Fin.isValue,
      Fin.zero_eta, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, smul_eq_mul]
    positivity
  · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Fin.mk_one, Fin.isValue,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
    positivity

private lemma pos_entries_finite_case {M' B : Matrix (Fin 2) (Fin 2) ℝ}
    {mu u alpha beta s : ℝ} (hba : 0 < beta - alpha) (hmu_pos : 0 < mu)
    (hmu_diff : 0 < mu - mu⁻¹) (hua : 0 < u - alpha) (hub : 0 < beta - u)
    (hB_eq : B = ((1 / (beta - alpha)) • Matrix.of ![![1, -alpha], ![-1, beta]]) * M' *
      Matrix.of ![![beta, alpha], ![1, 1]])
    (hsmul_u : M'.mulVec ![u, 1] = mu • ![u, 1])
    (hs_out : s < alpha ∨ beta < s)
    (hsmul_s : M'.mulVec ![s, 1] = mu⁻¹ • ![s, 1]) :
    ∀ i j : Fin 2, 0 < B i j := by
  let G2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![beta, alpha], ![1, 1]]
  let G2inv : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / (beta - alpha)) • Matrix.of ![![1, -alpha], ![-1, beta]]
  have hB_eq' : B = G2inv * M' * G2 := hB_eq
  have hus_ne : u - s ≠ 0 := by rcases hs_out with hslt | hsgt <;> linarith
  have hvec_x : ∀ x : ℝ, M'.mulVec ![x, 1] =
      ((mu * (x - s)) / (u - s)) • ![u, 1] + ((mu⁻¹ * (u - x)) / (u - s)) • ![s, 1] := by
    intro x
    have hcomb : (![x, 1] : Fin 2 → ℝ) =
        ((x - s) / (u - s)) • ![u, 1] + ((u - x) / (u - s)) • ![s, 1] := by
      ext i; fin_cases i <;> simp <;> field_simp [hus_ne] <;> ring
    nth_rw 1 [hcomb]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hsmul_u, hsmul_s,
      smul_smul, smul_smul]
    congr 2 <;> ring
  have hB_entries : B = (1 / (beta - alpha)) •
      Matrix.of
        ![![(mu * (beta - s) * (u - alpha) - mu⁻¹ * (beta - u) * (s - alpha)) / (u - s),
            (mu - mu⁻¹) * (alpha - s) * (u - alpha) / (u - s)],
          ![(mu - mu⁻¹) * (beta - s) * (beta - u) / (u - s),
            (mu * (alpha - s) * (beta - u) + mu⁻¹ * (u - alpha) * (beta - s)) / (u - s)]] := by
    have hcol0 : B.mulVec ![1, 0] = G2inv.mulVec (M'.mulVec ![beta, 1]) := by
      have hG2_0 : G2.mulVec ![1, 0] = ![beta, 1] := by
        ext i; fin_cases i <;> simp [G2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hB_eq', ← Matrix.mulVec_mulVec, hG2_0, ← Matrix.mulVec_mulVec]
    have hcol1 : B.mulVec ![0, 1] = G2inv.mulVec (M'.mulVec ![alpha, 1]) := by
      have hG2_1 : G2.mulVec ![0, 1] = ![alpha, 1] := by
        ext i; fin_cases i <;> simp [G2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hB_eq', ← Matrix.mulVec_mulVec, hG2_1, ← Matrix.mulVec_mulVec]
    rw [hvec_x beta] at hcol0
    rw [hvec_x alpha] at hcol1
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two]
    have h00 := congrFun hcol0 0
    have h10 := congrFun hcol0 1
    have h01 := congrFun hcol1 0
    have h11 := congrFun hcol1 1
    simp only [G2inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero,
      zero_add] at h00 h10 h01 h11 ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [h00]; field_simp [hus_ne]; ring
    · rw [h01]; field_simp [hus_ne]; ring
    · rw [h10]; field_simp [hus_ne]; ring
    · rw [h11]; field_simp [hus_ne]; ring
  intro i j
  rw [hB_entries]
  rcases hs_out with hslt | hsgt
  · have hus : 0 < u - s := by linarith
    have hbs : 0 < beta - s := by linarith
    have has : 0 < alpha - s := by linarith
    fin_cases i <;> fin_cases j
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Fin.zero_eta, Fin.isValue,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, smul_eq_mul, gt_iff_lt]
      have heq : mu * (beta - s) * (u - alpha) - mu⁻¹ * (beta - u) * (s - alpha) =
          mu * (beta - s) * (u - alpha) + mu⁻¹ * (beta - u) * (alpha - s) := by ring
      rw [heq]; positivity
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Fin.zero_eta, Fin.isValue,
        Fin.mk_one, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, smul_eq_mul, gt_iff_lt]
      positivity
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Fin.mk_one, Fin.isValue,
        Fin.zero_eta, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, smul_eq_mul, gt_iff_lt]
      positivity
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Fin.mk_one, Fin.isValue,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, gt_iff_lt]
      positivity
  · have hsu : 0 < s - u := by linarith
    have hsb : 0 < s - beta := by linarith
    have hsa : 0 < s - alpha := by linarith
    fin_cases i <;> fin_cases j
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Fin.zero_eta, Fin.isValue,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, smul_eq_mul, gt_iff_lt]
      have heq : (mu * (beta - s) * (u - alpha) - mu⁻¹ * (beta - u) * (s - alpha)) / (u - s) =
          (mu * (s - beta) * (u - alpha) + mu⁻¹ * (beta - u) * (s - alpha)) / (s - u) := by
        field_simp [hus_ne, hsu.ne']; ring
      rw [heq]; positivity
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Fin.zero_eta, Fin.isValue,
        Fin.mk_one, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, smul_eq_mul, gt_iff_lt]
      have heq : (mu - mu⁻¹) * (alpha - s) * (u - alpha) / (u - s) =
          (mu - mu⁻¹) * (s - alpha) * (u - alpha) / (s - u) := by
        field_simp [hus_ne, hsu.ne']; ring
      rw [heq]; positivity
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Fin.mk_one, Fin.isValue,
        Fin.zero_eta, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, smul_eq_mul, gt_iff_lt]
      have heq : (mu - mu⁻¹) * (beta - s) * (beta - u) / (u - s) =
          (mu - mu⁻¹) * (s - beta) * (beta - u) / (s - u) := by
        field_simp [hus_ne, hsu.ne']; ring
      rw [heq]; positivity
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, one_div, Fin.mk_one, Fin.isValue,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, gt_iff_lt]
      have heq : (mu * (alpha - s) * (beta - u) + mu⁻¹ * (u - alpha) * (beta - s)) / (u - s) =
          (mu * (s - alpha) * (beta - u) + mu⁻¹ * (u - alpha) * (s - beta)) / (s - u) := by
        field_simp [hus_ne, hsu.ne']; ring
      rw [heq]; positivity

private lemma positive_entries_of_conjugated_hyperbolic {M : Matrix (Fin 2) (Fin 2) ℝ}
    {xi u alpha beta : ℝ} (hdetM : M.det = 1) (hmu : 1 < |xi|)
    (hualpha : alpha < u) (hubeta : u < beta) (hmul_u : M.mulVec ![u, 1] = xi • ![u, 1])
    (hsrc : M.mulVec ![1, 0] = xi⁻¹ • ![1, 0] ∨
      ∃ s : ℝ, (s < alpha ∨ beta < s) ∧ M.mulVec ![s, 1] = xi⁻¹ • ![s, 1]) :
    let sgn : ℝ := if 0 < xi then 1 else -1
    let G2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![beta, alpha], ![1, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := sgn • (G2⁻¹ * M * G2)
    (sgn = 1 ∨ sgn = -1) ∧ B.det = 1 ∧ ∀ i j : Fin 2, 0 < B i j := by
  have hba : 0 < beta - alpha := by linarith
  set sgn : ℝ := if 0 < xi then 1 else -1
  have hsgn_cases : sgn = 1 ∨ sgn = -1 := by dsimp [sgn]; split_ifs <;> simp
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn_cases with hs | hs <;> simp [hs]
  set mu : ℝ := sgn * xi
  have hmu_eq : mu = |xi| := by
    dsimp [mu, sgn]
    split_ifs with hxi0
    · rw [one_mul, abs_of_pos hxi0]
    · have hxi_neg : xi < 0 := lt_of_le_of_ne (not_lt.mp hxi0)
        (fun h0 ↦ by rw [h0, abs_zero] at hmu; linarith)
      rw [neg_one_mul, abs_of_neg hxi_neg]
  have hmu_gt : 1 < mu := hmu_eq ▸ hmu
  have hmu_pos : 0 < mu := by linarith
  have hmu_diff : 0 < mu - mu⁻¹ := by have := inv_lt_one_of_one_lt₀ hmu_gt; linarith
  have hsgn_inv : sgn * xi⁻¹ = mu⁻¹ := by
    have hxi_ne : xi ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hmu; linarith
    have hsgn_ne : sgn ≠ 0 := by rcases hsgn_cases with h | h <;> simp [h]
    dsimp [mu]; field_simp [hxi_ne, hsgn_ne]; linear_combination hsgn_sq
  set G2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![beta, alpha], ![1, 1]]
  have hG2_det : G2.det = beta - alpha := by rw [Matrix.det_fin_two]; simp [G2]
  have hG2_unit : IsUnit G2.det := IsUnit.mk0 _ (hG2_det ▸ hba.ne')
  let G2inv : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / (beta - alpha)) • Matrix.of ![![1, -alpha], ![-1, beta]]
  have hG2_mul_inv : G2inv * G2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G2, G2inv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      · field_simp [hba.ne']; ring
  have hG2_inv_eq : G2⁻¹ = G2inv := by
    calc G2⁻¹ = 1 * G2⁻¹ := (Matrix.one_mul _).symm
      _ = (G2inv * G2) * G2⁻¹ := by rw [hG2_mul_inv]
      _ = G2inv * (G2 * G2⁻¹) := Matrix.mul_assoc _ _ _
      _ = G2inv := by rw [Matrix.mul_nonsing_inv G2 hG2_unit, Matrix.mul_one]
  set B : Matrix (Fin 2) (Fin 2) ℝ := sgn • (G2⁻¹ * M * G2)
  have hB_det : B.det = 1 := by
    dsimp [B]
    rw [Matrix.det_smul, Fintype.card_fin, hsgn_sq, one_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_nonsing_inv, hdetM, mul_one, Ring.inverse_mul_cancel _ hG2_unit]
  have hB_eq : B = ((1 / (beta - alpha)) • Matrix.of ![![1, -alpha], ![-1, beta]]) *
      (sgn • M) * Matrix.of ![![beta, alpha], ![1, 1]] := by
    calc B = sgn • (G2inv * M * G2) := by dsimp [B]; rw [hG2_inv_eq]
      _ = (sgn • (G2inv * M)) * G2 := (Matrix.smul_mul _ _ _).symm
      _ = (G2inv * (sgn • M)) * G2 := by rw [← Matrix.mul_smul]
  have hsmul_u : (sgn • M).mulVec ![u, 1] = mu • ![u, 1] := by
    rw [Matrix.smul_mulVec, hmul_u, smul_smul]
  have hua : 0 < u - alpha := by linarith
  have hub : 0 < beta - u := by linarith
  refine ⟨hsgn_cases, hB_det, ?_⟩
  change ∀ i j : Fin 2, 0 < B i j
  rcases hsrc with hinf | ⟨s, hs_out, hmul_s⟩
  · have hsmul_inf : (sgn • M).mulVec ![1, 0] = mu⁻¹ • ![1, 0] := by
      rw [Matrix.smul_mulVec, hinf, smul_smul, hsgn_inv]
    exact pos_entries_pole_case hba hmu_pos hmu_diff hua hub hB_eq hsmul_u hsmul_inf
  · have hsmul_s : (sgn • M).mulVec ![s, 1] = mu⁻¹ • ![s, 1] := by
      rw [Matrix.smul_mulVec, hmul_s, smul_smul, hsgn_inv]
    exact pos_entries_finite_case hba hmu_pos hmu_diff hua hub hB_eq hsmul_u hs_out hsmul_s

private lemma conj_mulVec_eigenvector {G M : Matrix (Fin 2) (Fin 2) ℝ} (hG : IsUnit G.det)
    {w v : Fin 2 → ℝ} {hw : G.mulVec w ≠ 0} {hv : v ≠ 0} {xi : ℝ}
    (hmk : Projectivization.mk ℝ (G.mulVec w) hw = Projectivization.mk ℝ v hv)
    (hmul : M.mulVec v = xi • v) :
    (G⁻¹ * M * G).mulVec w = xi • w := by
  rw [Projectivization.mk_eq_mk_iff'] at hmk
  obtain ⟨c, hc⟩ := hmk
  have hmul1 : M.mulVec (G.mulVec w) = xi • G.mulVec w := by
    rw [← hc, Matrix.mulVec_smul, hmul, smul_smul, mul_comm, ← smul_smul]
  calc (G⁻¹ * M * G).mulVec w
      = G⁻¹.mulVec (M.mulVec (G.mulVec w)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = xi • w := by
          rw [hmul1, Matrix.mulVec_smul]
          congr 1
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hG, Matrix.one_mulVec]

/-- Simultaneous projective conjugation of hyperbolic block propagation matrices sharing a
source-avoiding connected sink component into strictly positive $\mathrm{SL}(2, \mathbb{R})$
matrices up to sign. -/
lemma exists_conj_pos_sl_of_sink_connected {D : ℕ} (d0 : Fin D)
    (blocks : Fin D → ResonatorBlock) (lambda : ℝ) (hgap : SharedBandgap blocks lambda)
    {C : Set (ℙ ℝ (Fin 2 → ℝ))} (hC_conn : IsConnected C)
    (hC_disj : C ⊆ (Set.range fun d : Fin D ↦ sourceFixedPoint (blocks d) lambda (hgap d))ᶜ)
    (hC_sink : ∀ d : Fin D, sinkFixedPoint (blocks d) lambda (hgap d) ∈ C) :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (sgn : Fin D → ℝ) (B : Fin D → Matrix (Fin 2) (Fin 2) ℝ),
      G.det ≠ 0 ∧
      (∀ d : Fin D, (sgn d = 1 ∨ sgn d = -1) ∧ (B d).det = 1 ∧ (∀ i j : Fin 2, 0 < B d i j) ∧
        G⁻¹ * blockSymmPropMat (blocks d) lambda * G = sgn d • B d) := by
  classical
  obtain ⟨v0, hv0, hmk0, _⟩ := exists_rep_sourceFixedPoint (blocks d0) lambda (hgap d0)
  let G1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![v0 0, -v0 1], ![v0 1, v0 0]]
  have hG1_det_pos : 0 < G1.det := by
    rw [Matrix.det_fin_two]
    simp only [G1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    by_contra hle; push Not at hle
    have ha : v0 0 = 0 := by nlinarith [sq_nonneg (v0 0), sq_nonneg (v0 1)]
    have hb : v0 1 = 0 := by nlinarith [sq_nonneg (v0 0), sq_nonneg (v0 1)]
    exact hv0 (by ext i; fin_cases i <;> assumption)
  have hG1_col0 : G1.mulVec ![1, 0] = v0 := by
    ext i; fin_cases i <;> simp [G1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  set pole := Projectivization.mk ℝ (G1.mulVec ![1, 0])
    (mulVec_ne_zero_of_det_ne_zero hG1_det_pos.ne' (fun h ↦ by simpa using congrFun h 0))
  have hpole_eq : pole = sourceFixedPoint (blocks d0) lambda (hgap d0) := by
    rw [← hmk0, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by simp [hG1_col0]⟩
  have hpole_notMem : pole ∉ C := fun hmem ↦ hC_disj (by simpa [hpole_eq] using hmem) ⟨d0, rfl⟩
  set I : Set ℝ := chartMap G1 hG1_det_pos.ne' ⁻¹' C
  have hI_conn : IsConnected I :=
    isConnected_preimage_chartMap G1 hG1_det_pos.ne' hC_conn hpole_notMem
  have hI_ord : I.OrdConnected := hI_conn.isPreconnected.ordConnected
  have hex_u : ∀ d : Fin D, ∃ x : ℝ, chartMap G1 hG1_det_pos.ne' x =
      sinkFixedPoint (blocks d) lambda (hgap d) := fun d ↦
    exists_chartMap_eq_of_ne_pole G1 hG1_det_pos.ne' fun
        (heq : sinkFixedPoint (blocks d) lambda (hgap d) = pole) ↦
      hpole_notMem (heq ▸ hC_sink d)
  let xu : Fin D → ℝ := fun d ↦ (hex_u d).choose
  have hxu_spec : ∀ d : Fin D, chartMap G1 hG1_det_pos.ne' (xu d) =
      sinkFixedPoint (blocks d) lambda (hgap d) := fun d ↦ (hex_u d).choose_spec
  have hxu_mem : ∀ d : Fin D, xu d ∈ I := fun d ↦ by
    change chartMap G1 hG1_det_pos.ne' (xu d) ∈ C; rw [hxu_spec d]; exact hC_sink d
  have huniv_ne : (Finset.univ : Finset (Fin D)).Nonempty := ⟨d0, Finset.mem_univ d0⟩
  let u_min : ℝ := Finset.univ.inf' huniv_ne xu
  let u_max : ℝ := Finset.univ.sup' huniv_ne xu
  obtain ⟨dmin, _, hdmin⟩ := Finset.exists_mem_eq_inf' huniv_ne xu
  obtain ⟨dmax, _, hdmax⟩ := Finset.exists_mem_eq_sup' huniv_ne xu
  have hIcc_sub : Set.Icc u_min u_max ⊆ I :=
    hI_ord.out (by dsimp [u_min]; rw [hdmin]; exact hxu_mem dmin)
      (by dsimp [u_max]; rw [hdmax]; exact hxu_mem dmax)
  let isFinSrc (d : Fin D) : Prop := sourceFixedPoint (blocks d) lambda (hgap d) ≠ pole
  let xs (d : Fin D) : ℝ :=
    if h : isFinSrc d then (exists_chartMap_eq_of_ne_pole G1 hG1_det_pos.ne' h).choose else 0
  have hxs_spec : ∀ (d : Fin D) (h : isFinSrc d),
      chartMap G1 hG1_det_pos.ne' (xs d) = sourceFixedPoint (blocks d) lambda (hgap d) := by
    intro d h; simp only [xs, h, ↓reduceDIte]
    exact (exists_chartMap_eq_of_ne_pole G1 hG1_det_pos.ne' h).choose_spec
  have hxs_out : ∀ (d : Fin D), isFinSrc d → xs d < u_min ∨ u_max < xs d := by
    intro d h
    have hnotIcc : xs d ∉ Set.Icc u_min u_max := fun hmem ↦ by
      have hmemC : sourceFixedPoint (blocks d) lambda (hgap d) ∈ C := by
        rw [← hxs_spec d h]; exact hIcc_sub hmem
      exact hC_disj hmemC ⟨d, rfl⟩
    rw [Set.mem_Icc, not_and_or] at hnotIcc
    exact hnotIcc.imp lt_of_not_ge lt_of_not_ge
  let gapLow (d : Fin D) : ℝ := if isFinSrc d ∧ xs d < u_min then u_min - xs d else 1
  let gapHigh (d : Fin D) : ℝ := if isFinSrc d ∧ u_max < xs d then xs d - u_max else 1
  have hgapLow_pos : 0 < Finset.univ.inf' huniv_ne gapLow :=
    (Finset.lt_inf'_iff huniv_ne).mpr fun d _ ↦ by
      dsimp [gapLow]; split_ifs with h <;> [linarith [h.2]; exact zero_lt_one]
  have hgapHigh_pos : 0 < Finset.univ.inf' huniv_ne gapHigh :=
    (Finset.lt_inf'_iff huniv_ne).mpr fun d _ ↦ by
      dsimp [gapHigh]; split_ifs with h <;> [linarith [h.2]; exact zero_lt_one]
  let alpha : ℝ := u_min - Finset.univ.inf' huniv_ne gapLow / 2
  let beta : ℝ := u_max + Finset.univ.inf' huniv_ne gapHigh / 2
  have hxu_in : ∀ d : Fin D, alpha < xu d ∧ xu d < beta := fun d ↦ by
    have hmin : u_min ≤ xu d := Finset.inf'_le xu (Finset.mem_univ d)
    have hmax : xu d ≤ u_max := Finset.le_sup' xu (Finset.mem_univ d)
    dsimp [alpha, beta]
    exact ⟨by linarith [hgapLow_pos], by linarith [hgapHigh_pos]⟩
  have hxs_sep : ∀ d : Fin D, isFinSrc d → xs d < alpha ∨ beta < xs d := by
    intro d hd
    rcases hxs_out d hd with hlt | hgt
    · left
      have hle : Finset.univ.inf' huniv_ne gapLow ≤ gapLow d :=
        Finset.inf'_le gapLow (Finset.mem_univ d)
      have hgd : gapLow d = u_min - xs d := by simp [gapLow, hd, hlt]
      dsimp [alpha]; linarith
    · right
      have hle : Finset.univ.inf' huniv_ne gapHigh ≤ gapHigh d :=
        Finset.inf'_le gapHigh (Finset.mem_univ d)
      have hgd : gapHigh d = xs d - u_max := by simp [gapHigh, hd, hgt]
      dsimp [beta]; linarith
  have hba : 0 < beta - alpha := by linarith [(hxu_in d0).1, (hxu_in d0).2]
  let G2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![beta, alpha], ![1, 1]]
  have hG2_det : G2.det = beta - alpha := by rw [Matrix.det_fin_two]; simp [G2]
  let G : Matrix (Fin 2) (Fin 2) ℝ := G1 * G2
  have hG_det : G.det ≠ 0 := by
    rw [Matrix.det_mul, hG2_det]
    exact mul_ne_zero hG1_det_pos.ne' hba.ne'
  have hG1_unit : IsUnit G1.det := IsUnit.mk0 _ hG1_det_pos.ne'
  let Mconj (d : Fin D) : Matrix (Fin 2) (Fin 2) ℝ :=
    G1⁻¹ * blockSymmPropMat (blocks d) lambda * G1
  have hMconj_det : ∀ d : Fin D, (Mconj d).det = 1 := fun d ↦ by
    dsimp [Mconj]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, det_blockSymmPropMat, mul_one,
      Ring.inverse_mul_cancel _ hG1_unit]
  have hMconj_u : ∀ d : Fin D,
      (Mconj d).mulVec ![xu d, 1] = sinkEigenvalue (blocks d) lambda • ![xu d, 1] := by
    intro d
    obtain ⟨_, _, hmku, hmulu⟩ := exists_rep_sinkFixedPoint (blocks d) lambda (hgap d)
    have hmk_eq := (hxu_spec d).trans hmku.symm
    dsimp [chartMap] at hmk_eq
    dsimp [Mconj]
    exact conj_mulVec_eigenvector hG1_unit hmk_eq hmulu
  have hMconj_src : ∀ d : Fin D,
      (Mconj d).mulVec ![1, 0] = (sinkEigenvalue (blocks d) lambda)⁻¹ • ![1, 0] ∨
        ∃ s : ℝ, (s < alpha ∨ beta < s) ∧
          (Mconj d).mulVec ![s, 1] = (sinkEigenvalue (blocks d) lambda)⁻¹ • ![s, 1] := by
    intro d
    have hinv_eq : (sinkEigenvalue (blocks d) lambda)⁻¹ = sourceEigenvalue (blocks d) lambda := by
      have hmul := sourceEigenvalue_mul_sinkEigenvalue (hgap d)
      have hne : sinkEigenvalue (blocks d) lambda ≠ 0 := fun h0 ↦ by
        have h := one_lt_abs_sinkEigenvalue (hgap d); rw [h0, abs_zero] at h; linarith
      field_simp [hne]; linarith
    obtain ⟨_, _, hmks, hmuls⟩ := exists_rep_sourceFixedPoint (blocks d) lambda (hgap d)
    by_cases hd : isFinSrc d
    · right
      refine ⟨xs d, hxs_sep d hd, ?_⟩
      rw [hinv_eq]
      have hmk_eq := (hxs_spec d hd).trans hmks.symm
      dsimp [chartMap] at hmk_eq
      dsimp [Mconj]
      exact conj_mulVec_eigenvector hG1_unit hmk_eq hmuls
    · left
      rw [hinv_eq]
      have hpole_d : sourceFixedPoint (blocks d) lambda (hgap d) = pole := not_ne_iff.mp hd
      have hmk_eq := hpole_d.symm.trans hmks.symm
      dsimp [pole] at hmk_eq
      dsimp [Mconj]
      exact conj_mulVec_eigenvector hG1_unit hmk_eq hmuls
  let sgn (d : Fin D) : ℝ := if 0 < sinkEigenvalue (blocks d) lambda then 1 else -1
  let B (d : Fin D) : Matrix (Fin 2) (Fin 2) ℝ := sgn d • (G2⁻¹ * Mconj d * G2)
  refine ⟨G, sgn, B, hG_det, fun d ↦ ?_⟩
  rcases positive_entries_of_conjugated_hyperbolic (hMconj_det d)
      (one_lt_abs_sinkEigenvalue (hgap d)) (hxu_in d).1 (hxu_in d).2
      (hMconj_u d) (hMconj_src d) with ⟨hsgn_d, hBdet_d, hBpos_d⟩
  refine ⟨hsgn_d, hBdet_d, hBpos_d, ?_⟩
  have hsgn_sq : sgn d * sgn d = 1 := by
    dsimp [sgn]; rcases hsgn_d with h | h <;> rw [h] <;> norm_num
  dsimp [B, Mconj, G]
  rw [Matrix.mul_inv_rev G1 G2, smul_smul, hsgn_sq, one_smul]
  simp only [Matrix.mul_assoc]

end Papers.arxiv_2507_02096
