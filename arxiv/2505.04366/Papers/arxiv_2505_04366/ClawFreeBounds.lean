module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Bencs, Guus Regts, "Improved bounds
   on the zeros of the chromatic polynomial of graphs and claw-free graphs", arXiv:2505.04366
   (v2), https://arxiv.org/abs/2505.04366v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2505_04366.StarTreeLifting

/-!
# Zero-Free Disks and Chromatic-Root Bounds for Claw-Free Graphs

Formalization of the claw-free zero-free disk theorem and the
uniform $3.81 \Delta(G)$ chromatic-root bound for claw-free graphs in
Section 5 of Ferenc Bencs and Guus Regts,
*Improved bounds on the zeros of the chromatic polynomial of graphs and claw-free graphs*
(`arXiv:2505.04366v2`, `SubmissionCTrervision.tex`).

Re-exports `Papers.arxiv_2505_04366.StarTreeLifting` (`\label{lem:structure bad}`,
`bad_starForestOn_pair_structure`, `lem_structure_bad_counterexample_cycleGraph_four`).

All proofs hold under standard Lean axioms.

## Main declarations

- **Zero-free disk for claw-free graphs**:
  `clawFreeBoundH`, `clawFreeBoundF`, `forestPolynomial_aeval_ne_zero_of_isClawFree`.
- **Uniform $3.81 \Delta(G)$ chromatic-root bound**:
  `norm_le_of_isClawFree_of_aeval_chromaticPolynomial_eq_zero`,
  `completeGraph_fin_three_clawFree_chromatic_root_witness`.

## Source correspondence

- `\label{thm:main claw-free}` (`SubmissionCTrervision.tex:965-1047`): `clawFreeBoundH`,
  `clawFreeBoundF`, `forestPolynomial_aeval_ne_zero_of_isClawFree`.
- `\label{thm:main CF}` (`SubmissionCTrervision.tex:174-176, 1058-1063`):
  `norm_le_of_isClawFree_of_aeval_chromaticPolynomial_eq_zero`.

## Formalization notes

See `Papers.arxiv_2505_04366.StarTreeLifting` and `## Formalization Notes` in
`Papers/arxiv_2505_04366/README.md` regarding `\label{lem:structure bad}`.
-/

public section

namespace Papers.arxiv_2505_04366

open SimpleGraph


section ClawFreeZeroFreeAndMainBound

/-- Auxiliary bound function
$h(a, b) = \frac{b(1 - a)}{1 + b + b^2 / 4} +
  \left(\frac{b(1 - a)}{2 + 2 b + b^2 / 2}\right)^2 +
  \frac{b^2}{4}\left(1 - \frac{1}{1 + b + b^2 / 4}\right)$
for the claw-free zero-free disk criterion. -/
noncomputable def clawFreeBoundH (a b : ℝ) : ℝ :=
  b * (1 - a) / (1 + b + b ^ 2 / 4) +
    (b * (1 - a) / (2 + 2 * b + b ^ 2 / 2)) ^ 2 +
    b ^ 2 / 4 * (1 - 1 / (1 + b + b ^ 2 / 4))

lemma clawFreeBoundH_def (a b : ℝ) :
    clawFreeBoundH a b =
      b * (1 - a) / (1 + b + b ^ 2 / 4) +
        (b * (1 - a) / (2 + 2 * b + b ^ 2 / 2)) ^ 2 +
        b ^ 2 / 4 * (1 - 1 / (1 + b + b ^ 2 / 4)) := by rfl

/-- Radius numerator function $f(a, b) = \frac{b(1 - a)}{1 + b + b^2 / 4}$ for the claw-free
zero-free disk criterion. -/
noncomputable def clawFreeBoundF (a b : ℝ) : ℝ :=
  b * (1 - a) / (1 + b + b ^ 2 / 4)

lemma clawFreeBoundF_def (a b : ℝ) :
    clawFreeBoundF a b = b * (1 - a) / (1 + b + b ^ 2 / 4) := by rfl

private lemma maxDegree_induce_le_of_le {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (S : Set W) [Fintype S] [DecidableRel (H.induce S).Adj] :
    (H.induce S).maxDegree ≤ H.maxDegree := by
  refine maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
  let emb : (H.induce S).neighborSet x ↪ H.neighborSet x.1 :=
    ⟨fun w ↦ ⟨w.1.1, w.2⟩, fun a b h ↦
      Subtype.ext (Subtype.ext (congrArg (fun y : H.neighborSet x.1 ↦ (y : W)) h))⟩
  have h := Fintype.card_le_of_injective emb emb.injective
  rw [card_neighborSet_eq_degree, card_neighborSet_eq_degree] at h
  exact h.trans (H.degree_le_maxDegree x.1)

private def induceComplSingleIso {W : Type*} (H₀ : SimpleGraph W) {A : Set W} {w : W}
    (hw : w ∈ A) :
    (H₀.induce A).induce ({z : A | z = ⟨w, hw⟩}ᶜ : Set A) ≃g H₀.induce (A \ {w}) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, fun h ↦ x.2 (Subtype.ext (Set.mem_singleton_iff.mp h))⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, fun h ↦ y.2.2 (Set.mem_singleton_iff.mpr
        (congrArg Subtype.val h))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

private lemma sum_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℂ) (d : ℂ) :
    (∑ i ∈ s, f i) / d = ∑ i ∈ s, (f i / d) := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private lemma telescope_ratio_induce_compl_le {W : Type*} [Finite W] (H₀ : SimpleGraph W)
    {x : ℂ} {a : ℝ} (_ha0 : 0 < a) (ha1 : a < 1)
    (h_nz : ∀ (A : Set W), Polynomial.aeval x (H₀.induce A).forestPolynomial ≠ 0)
    (h_step : ∀ (A : Set W) (w : A),
      ‖Polynomial.aeval x (H₀.induce A).forestPolynomial /
        Polynomial.aeval x ((H₀.induce A).induce ({w}ᶜ : Set A)).forestPolynomial - 1‖ ≤ a)
    (S : Set W) :
    ‖Polynomial.aeval x (H₀.induce Sᶜ).forestPolynomial /
      Polynomial.aeval x H₀.forestPolynomial‖ ≤ (1 / (1 - a)) ^ S.ncard := by
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha1
  have h1a_inv_pos : 0 < 1 / (1 - a) := div_pos one_pos h1a_pos
  have hpeel : ∀ (k : ℕ) (A : Set W), Sᶜ ⊆ A → (A ∩ S).ncard = k →
      ‖Polynomial.aeval x (H₀.induce Sᶜ).forestPolynomial /
        Polynomial.aeval x (H₀.induce A).forestPolynomial‖ ≤ (1 / (1 - a)) ^ k := by
    intro k; induction k with
    | zero =>
      intro A hScA hnc
      have hemp : A ∩ S = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hnc
      have hA_eq : A = Sᶜ := Set.Subset.antisymm
        (fun z hzA hzS ↦ Set.notMem_empty z (hemp ▸ ⟨hzA, hzS⟩)) hScA
      subst hA_eq
      rw [div_self (h_nz Sᶜ), norm_one, pow_zero]
    | succ k ih =>
      intro A hScA hnc
      obtain ⟨w, hwA, hwS⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (A ∩ S).ncard ≠ 0)
      let A' : Set W := A \ {w}
      have hScA' : Sᶜ ⊆ A' := fun z hzSc ↦
        ⟨hScA hzSc, fun hzw ↦ hzSc (Set.mem_singleton_iff.mp hzw ▸ hwS)⟩
      have hnc' : (A' ∩ S).ncard = k := by
        have hdiff : A' ∩ S = (A ∩ S) \ {w} := by
          ext z; simp only [A', Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]; tauto
        have hw_mem : w ∈ A ∩ S := ⟨hwA, hwS⟩
        rw [hdiff, Set.ncard_sdiff_singleton_of_mem hw_mem, hnc]; omega
      have hF_iso : ((H₀.induce A).induce ({⟨w, hwA⟩}ᶜ : Set A)).forestPolynomial =
          (H₀.induce A').forestPolynomial :=
        (induceComplSingleIso H₀ hwA).forestPolynomial_eq
      have hstep_w := h_step A ⟨w, hwA⟩
      rw [hF_iso] at hstep_w
      let r : ℂ := Polynomial.aeval x (H₀.induce A).forestPolynomial /
        Polynomial.aeval x (H₀.induce A').forestPolynomial
      have hr_ge : 1 - a ≤ ‖r‖ := by
        have htri : ‖(1 : ℂ)‖ ≤ ‖r‖ + ‖1 - r‖ := by simpa using norm_add_le r (1 - r)
        rw [norm_one, norm_sub_rev] at htri
        linarith
      have hinv_le : ‖Polynomial.aeval x (H₀.induce A').forestPolynomial /
          Polynomial.aeval x (H₀.induce A).forestPolynomial‖ ≤ 1 / (1 - a) := by
        have hrev : Polynomial.aeval x (H₀.induce A').forestPolynomial /
            Polynomial.aeval x (H₀.induce A).forestPolynomial = 1 / r := by
          dsimp [r]; rw [one_div_div]
        rw [hrev, norm_div, norm_one]
        exact div_le_div_of_nonneg_left zero_le_one h1a_pos hr_ge
      have hmul : Polynomial.aeval x (H₀.induce Sᶜ).forestPolynomial /
            Polynomial.aeval x (H₀.induce A).forestPolynomial =
          (Polynomial.aeval x (H₀.induce Sᶜ).forestPolynomial /
            Polynomial.aeval x (H₀.induce A').forestPolynomial) *
          (Polynomial.aeval x (H₀.induce A').forestPolynomial /
            Polynomial.aeval x (H₀.induce A).forestPolynomial) := by
        rw [div_mul_div_cancel₀ (h_nz A')]
      rw [hmul, norm_mul, pow_succ]
      exact mul_le_mul (ih A' hScA' hnc') hinv_le (norm_nonneg _) (pow_nonneg h1a_inv_pos.le k)
  have huniv_iso : H₀.induce (Set.univ : Set W) ≃g H₀ :=
    { toEquiv := Equiv.Set.univ W, map_rel_iff' := Iff.rfl }
  have hnc_S : ((Set.univ : Set W) ∩ S).ncard = S.ncard := by rw [Set.univ_inter]
  have hres := hpeel S.ncard Set.univ (Set.subset_univ _) hnc_S
  rwa [huniv_iso.forestPolynomial_eq] at hres

/-- **Zero-free disk for the forest polynomial of bounded-degree claw-free graphs**: if
`a ∈ (0, 1)` and `b > 0` satisfy `clawFreeBoundH a b < a`, then for every `Δ : ℕ`, every finite
claw-free graph `G` with `G.maxDegree ≤ Δ`, and every `x : ℂ` with
`‖x‖ ≤ clawFreeBoundF a b / Δ`, `Polynomial.aeval x G.forestPolynomial ≠ 0`. -/
theorem forestPolynomial_aeval_ne_zero_of_isClawFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hbound : clawFreeBoundH a b < a)
    (Δ : ℕ) (hcf : G.IsClawFree) (hmax : G.maxDegree ≤ Δ)
    {x : ℂ} (hx : ‖x‖ ≤ clawFreeBoundF a b / (Δ : ℝ)) :
    Polynomial.aeval x G.forestPolynomial ≠ 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le Δ) with rfl | hΔ_pos
  · have hbot : G = ⊥ := by
      ext u w; simp only [bot_adj, iff_false]
      intro hadj
      have hdeg := (G.degree_le_maxDegree u).trans hmax
      have hm : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hadj
      have hpos := Finset.card_pos.mpr ⟨w, hm⟩
      rw [G.card_neighborFinset_eq_degree] at hpos; omega
    subst hbot
    rw [forestPolynomial_bot, map_one]
    exact one_ne_zero
  · have h1a_pos : 0 < 1 - a := sub_pos.mpr ha1
    let q : ℝ := 1 + b + b ^ 2 / 4
    have hq_gt1 : 1 < q := by dsimp [q]; nlinarith
    have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
    have hΔ_real_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ_pos
    let y : ℝ := ‖x‖ / (1 - a)
    have hy_nonneg : 0 ≤ y := div_nonneg (norm_nonneg x) h1a_pos.le
    have hy_le : y ≤ b / (q * (Δ : ℝ)) := by
      dsimp [y]
      rw [div_le_iff₀ h1a_pos]
      have hx' : ‖x‖ ≤ b * (1 - a) / (q * (Δ : ℝ)) := by
        simpa [clawFreeBoundF_def, q, div_div] using hx
      exact hx'.trans_eq (by field_simp)
    have hmain : ∀ (m : ℕ) {W : Type _} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        Fintype.card W ≤ m → H.IsClawFree → H.maxDegree ≤ Δ →
        Polynomial.aeval x H.forestPolynomial ≠ 0 ∧
          ∀ v : W, ‖Polynomial.aeval x H.forestPolynomial /
            Polynomial.aeval x (H.induce ({v}ᶜ : Set W)).forestPolynomial - 1‖ ≤ a := by
      intro m; induction m with
      | zero =>
        intro W _ H _ hcard _ _
        have _ : IsEmpty W := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hcard)
        rw [forestPolynomial_of_isEmpty, map_one]
        exact ⟨one_ne_zero, fun v ↦ isEmptyElim v⟩
      | succ m ih =>
        intro W _ H _ hcard hcfH hmaxH
        by_cases hemp : IsEmpty W
        · exact ih H (by rw [Fintype.card_eq_zero]; exact Nat.zero_le m) hcfH hmaxH
        · classical
          have hneW : Nonempty W := not_isEmpty_iff.mp hemp
          have hratio : ∀ v : W,
              let H' := H.induce ({v}ᶜ : Set W)
              Polynomial.aeval x H'.forestPolynomial ≠ 0 ∧
                ‖Polynomial.aeval x H.forestPolynomial /
                  Polynomial.aeval x H'.forestPolynomial - 1‖ ≤ a := by
            intro v H'
            let _ : Fintype ({v}ᶜ : Set W) := Fintype.ofFinite _
            let _ : DecidableRel H'.Adj := Classical.decRel _
            have hcard' : Fintype.card ({v}ᶜ : Set W) ≤ m := by
              have hc : Fintype.card ({v}ᶜ : Set W) = Fintype.card W - 1 := by
                rw [Fintype.card_of_subtype (Finset.univ.erase v) fun z ↦ by simp]
                simp
              omega
            have hcf' : H'.IsClawFree := isClawFree_induce hcfH _
            have hmax' : H'.maxDegree ≤ Δ := (maxDegree_induce_le_of_le H _).trans hmaxH
            have hH'_nz : Polynomial.aeval x H'.forestPolynomial ≠ 0 :=
              (ih H' hcard' hcf' hmax').1
            refine ⟨hH'_nz, ?_⟩
            have hH'_sub_nz : ∀ A : Set ({v}ᶜ : Set W),
                Polynomial.aeval x (H'.induce A).forestPolynomial ≠ 0 := fun A ↦ by
              let _ : Fintype A := Fintype.ofFinite A
              let _ : DecidableRel (H'.induce A).Adj := Classical.decRel _
              have hcA : Fintype.card A ≤ m :=
                (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hcard'
              exact (ih (H'.induce A) hcA (isClawFree_induce hcf' A)
                ((maxDegree_induce_le_of_le H' A).trans hmax')).1
            have hH'_sub_step : ∀ (A : Set ({v}ᶜ : Set W)) (w : A),
                ‖Polynomial.aeval x (H'.induce A).forestPolynomial /
                  Polynomial.aeval x ((H'.induce A).induce ({w}ᶜ : Set A)).forestPolynomial - 1‖ ≤
                  a := fun A w ↦ by
              let _ : Fintype A := Fintype.ofFinite A
              let _ : DecidableRel (H'.induce A).Adj := Classical.decRel _
              have hcA : Fintype.card A ≤ m :=
                (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hcard'
              exact (ih (H'.induce A) hcA (isClawFree_induce hcf' A)
                ((maxDegree_induce_le_of_le H' A).trans hmax')).2 w
            have htel : ∀ S : Set ({v}ᶜ : Set W),
                ‖Polynomial.aeval x (H'.induce Sᶜ).forestPolynomial /
                  Polynomial.aeval x H'.forestPolynomial‖ ≤ (1 / (1 - a)) ^ S.ncard :=
              telescope_ratio_induce_compl_le H' ha0 ha1 hH'_sub_nz hH'_sub_step
            obtain ⟨linV, hv_min, -⟩ := exists_vertexLinearOrder_min_neighbors H v
            let ord := @edgeLexLinearOrder W linV
            let ord' := comapEdgeLinearOrder ord
              (Function.Embedding.subtype (· ∈ ({v}ᶜ : Set W)))
            let Trees := {T : Set (Sym2 W) // IsStarTreeAt H linV ord v T ∧ 1 ≤ T.ncard}
            let _ : Fintype Trees := Fintype.ofFinite _
            have hrec := aeval_forestPolynomial_eq_induce_compl_add_finsum_isStarTreeAt
              H linV ord v x
            rw [finsum_eq_sum_of_fintype] at hrec
            have hdiff_eq : Polynomial.aeval x H.forestPolynomial /
                Polynomial.aeval x H'.forestPolynomial - 1 =
                ∑ T : Trees, x ^ T.1.ncard *
                  (Polynomial.aeval x (H.induce (rootedTreeVerts v T.1)ᶜ).forestPolynomial /
                    Polynomial.aeval x H'.forestPolynomial) := by
              rw [hrec, add_div, div_self hH'_nz, add_sub_cancel_left, sum_div_eq]
              exact Finset.sum_congr rfl fun T _ ↦ mul_div_assoc _ _ _
            let rootNbhd (T : Trees) : Finset ({v}ᶜ : Set W) :=
              Finset.univ.filter fun u : ({v}ᶜ : Set W) ↦ s(v, u.1) ∈ T.1
            have hrootNbhd_props : ∀ T : Trees,
                ((rootNbhd T).map ⟨Subtype.val, Subtype.val_injective⟩ : Set W) ⊆
                  H.neighborSet v ∧
                H.IsIndepSet ((rootNbhd T).map ⟨Subtype.val, Subtype.val_injective⟩ : Set W) ∧
                ((rootNbhd T).card = 1 ∨ (rootNbhd T).card = 2) := by
              intro T
              obtain ⟨hstT, _⟩ := (isStarTreeAt_iff_of_le (fun z _ ↦ hv_min z)).mp T.2.1
              obtain ⟨hT_eq, hU_adj, hrf'⟩ := rootSplit_of_isRootedTreeAt hstT.isRootedTreeAt
              have hsubN : ((rootNbhd T).map ⟨Subtype.val, Subtype.val_injective⟩ : Set W) ⊆
                  H.neighborSet v := by
                intro z hz
                obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz)
                simp only [rootNbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                exact hU_adj u hu
              have hindN : H.IsIndepSet
                  ((rootNbhd T).map ⟨Subtype.val, Subtype.val_injective⟩ : Set W) := by
                intro z₁ hz₁ z₂ hz₂ hne hadj
                obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz₁)
                obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz₂)
                simp only [rootNbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
                have hd₁ : (SimpleGraph.fromEdgeSet T.1).dist v u₁.1 = 1 :=
                  dist_eq_one_iff_adj.mpr ⟨hu₁, (hU_adj u₁ hu₁).ne⟩
                have hd₂ : (SimpleGraph.fromEdgeSet T.1).dist v u₂.1 = 1 :=
                  dist_eq_one_iff_adj.mpr ⟨hu₂, (hU_adj u₂ hu₂).ne⟩
                exact hstT.2 v (Set.mem_singleton v) 1
                  ⟨⟨Walk.cons ⟨hu₁, (hU_adj u₁ hu₁).ne⟩ Walk.nil⟩, hd₁⟩
                  ⟨⟨Walk.cons ⟨hu₂, (hU_adj u₂ hu₂).ne⟩ Walk.nil⟩, hd₂⟩ hne hadj
              have hle2 : (rootNbhd T).card ≤ 2 := by
                have := card_le_two_of_subset_neighborSet_of_isIndepSet hcfH hsubN hindN
                simpa using this
              have hge1 : 1 ≤ (rootNbhd T).card := by
                by_contra! hc0
                have hempU : {u : ({v}ᶜ : Set W) | s(v, u.1) ∈ T.1} = ∅ := by
                  ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                  intro hu
                  have hm : u ∈ rootNbhd T := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
                  have := Finset.card_pos.mpr ⟨u, hm⟩; omega
                have hempF : {e : Sym2 ({v}ᶜ : Set W) | Sym2.map Subtype.val e ∈ T.1} = ∅ := by
                  ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                  intro he
                  obtain ⟨_, -, u, hu, -⟩ := hrf'.2.2.1 e he
                  rw [hempU] at hu; exact hu
                have hT0 : T.1 = ∅ := by
                  rw [hT_eq, hempU, hempF, liftStarTree_def]; simp
                have hnc := T.2.2; rw [hT0, Set.ncard_empty] at hnc; omega
              exact ⟨hsubN, hindN, by omega⟩
            let Indep₁ : Finset (Finset ({v}ᶜ : Set W)) :=
              Finset.univ.filter fun U ↦
                (∀ u ∈ U, H.Adj v u.1) ∧
                H.IsIndepSet ((U.map ⟨Subtype.val, Subtype.val_injective⟩ : Set W)) ∧
                U.card = 1
            let Indep₂ : Finset (Finset ({v}ᶜ : Set W)) :=
              Finset.univ.filter fun U ↦
                (∀ u ∈ U, H.Adj v u.1) ∧
                H.IsIndepSet ((U.map ⟨Subtype.val, Subtype.val_injective⟩ : Set W)) ∧
                U.card = 2
            have hmaps : ∀ T ∈ (Finset.univ : Finset Trees), rootNbhd T ∈ Indep₁ ∪ Indep₂ := by
              intro T _
              obtain ⟨hsubN, hindN, hc12⟩ := hrootNbhd_props T
              have hall_adj : ∀ u ∈ rootNbhd T, H.Adj v u.1 := fun u hu ↦
                hsubN (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u, hu, rfl⟩))
              rw [Finset.mem_union]
              rcases hc12 with hc1 | hc2
              · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_adj, hindN, hc1⟩)
              · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_adj, hindN, hc2⟩)
            have hdisj₁₂ : Disjoint Indep₁ Indep₂ := by
              rw [Finset.disjoint_left]
              intro U h₁ h₂
              have c1 := (Finset.mem_filter.mp h₁).2.2.2
              have c2 := (Finset.mem_filter.mp h₂).2.2.2
              omega
            let term (T : Trees) : ℂ :=
              x ^ T.1.ncard *
                (Polynomial.aeval x (H.induce (rootedTreeVerts v T.1)ᶜ).forestPolynomial /
                  Polynomial.aeval x H'.forestPolynomial)
            rw [← Finset.sum_fiberwise_of_maps_to hmaps term,
              Finset.sum_union hdisj₁₂] at hdiff_eq
            have hfiber₁ : ∀ U ∈ Indep₁,
                (∑ T ∈ Finset.univ.filter (fun T : Trees ↦ rootNbhd T = U), term T) = x := by
              intro U hU
              obtain ⟨hall_adj, _, hc1⟩ := (Finset.mem_filter.mp hU).2
              obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
              have hu_adj : H.Adj v u.1 := hall_adj u (Finset.mem_singleton_self u)
              obtain ⟨linV', hu_min⟩ := exists_vertexLinearOrder_min u
              let FType := {F : Set (Sym2 ({v}ᶜ : Set W)) // IsStarTreeAt H' linV' ord' u F}
              let _ : Fintype FType := Fintype.ofFinite _
              let eqv₁ : FType ≃ {T : Trees // T ∈ Finset.univ.filter (fun T ↦ rootNbhd T = {u})} :=
                { toFun := fun F ↦
                    have hstT : IsStarTreeAt H linV ord v (liftStarTree v {u} F.1) :=
                      (liftStarTree_singleton_iff ord hv_min hu_adj hu_min F.1).mpr F.2
                    have hncT : 1 ≤ (liftStarTree v {u} F.1).ncard := by
                      rw [ncard_liftStarTree, Set.ncard_singleton]; omega
                    ⟨⟨liftStarTree v {u} F.1, hstT, hncT⟩, Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, by
                        ext w; simp [rootNbhd, mem_liftStarTree_v_iff]⟩⟩
                  invFun := fun T ↦
                    let F₀ := {e : Sym2 ({v}ᶜ : Set W) | Sym2.map Subtype.val e ∈ T.1.1}
                    have hU_eq : {w : ({v}ᶜ : Set W) | s(v, w.1) ∈ T.1.1} = {u} := by
                      have hnb : rootNbhd (T.1 : Trees) = {u} := (Finset.mem_filter.mp T.2).2
                      ext w
                      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← Finset.mem_singleton,
                        ← hnb, rootNbhd, Finset.mem_filter, Finset.mem_univ, true_and]
                    have hT_eq : T.1.1 = liftStarTree v {u} F₀ := by
                      obtain ⟨heq, -⟩ := rootSplit_of_isRootedTreeAt T.1.2.1.isRootedTreeAt
                      rwa [hU_eq] at heq
                    ⟨F₀, (liftStarTree_singleton_iff ord hv_min hu_adj hu_min F₀).mp
                      (hT_eq ▸ T.1.2.1)⟩
                  left_inv := fun F ↦ Subtype.ext (preimage_liftStarTree {u} F.1)
                  right_inv := fun T ↦ by
                    apply Subtype.ext; apply Subtype.ext
                    change liftStarTree v {u} {e | Sym2.map Subtype.val e ∈ T.1.1} = T.1.1
                    have hnb : rootNbhd (T.1 : Trees) = {u} := (Finset.mem_filter.mp T.2).2
                    have hU_eq : {w : ({v}ᶜ : Set W) | s(v, w.1) ∈ T.1.1} = {u} := by
                      ext w
                      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← Finset.mem_singleton,
                        ← hnb, rootNbhd, Finset.mem_filter, Finset.mem_univ, true_and]
                    obtain ⟨heq, -⟩ := rootSplit_of_isRootedTreeAt T.1.2.1.isRootedTreeAt
                    exact (hU_eq ▸ heq).symm }
              rw [← Finset.sum_coe_sort (Finset.univ.filter fun T : Trees ↦ rootNbhd T = {u}),
                ← eqv₁.sum_comp]
              have hexp := aeval_forestPolynomial_eq_finsum_isStarForestOn H' linV' ord' {u} x
              let _ : Fintype {F : Set (Sym2 ({v}ᶜ : Set W)) //
                IsStarForestOn H' linV' ord' {u} F} := Fintype.ofFinite _
              rw [finsum_eq_sum_of_fintype] at hexp
              have hterm₁ : ∀ F : FType, term (eqv₁ F).1 =
                  x * (x ^ F.1.ncard *
                    Polynomial.aeval x
                      (H'.induce (rootedForestVerts {u} F.1)ᶜ).forestPolynomial) /
                    Polynomial.aeval x H'.forestPolynomial := fun F ↦ by
                have heqv₁ : (eqv₁ F).1.1 = liftStarTree v {u} F.1 := rfl
                dsimp only [term]
                rw [heqv₁]
                have hU_adj : ∀ w ∈ ({u} : Set ({v}ᶜ : Set W)), H.Adj v w.1 :=
                  fun _ hw ↦ (Set.mem_singleton_iff.mp hw) ▸ hu_adj
                have hrfF : IsRootedForestOn H' {u} F.1 := F.2.isRootedTreeAt
                have hiso := (induceComplLiftIso H hU_adj hrfF).forestPolynomial_eq
                rw [ncard_liftStarTree, Set.ncard_singleton, pow_add, pow_one, hiso]
                ring
              simp_rw [hterm₁]
              rw [← sum_div_eq, ← Finset.mul_sum]
              change x * (∑ F : {F // IsStarForestOn H' linV' ord' {u} F},
                  x ^ F.1.ncard *
                    Polynomial.aeval x (H'.induce (rootedForestVerts {u} F.1)ᶜ).forestPolynomial) /
                  Polynomial.aeval x H'.forestPolynomial = x
              rw [← hexp, mul_div_cancel_right₀ x hH'_nz]
            have hfiber₂ : ∀ U ∈ Indep₂,
                ‖∑ T ∈ Finset.univ.filter (fun T : Trees ↦ rootNbhd T = U), term T‖ ≤
                  ‖x‖ ^ 2 + y ^ 2 * (q * (q - 1)) := by
              intro U hU
              obtain ⟨hall_adj, hindU, hc2⟩ := (Finset.mem_filter.mp hU).2
              let _ : LinearOrder ({v}ᶜ : Set W) :=
                comapVertexLinearOrder linV (Function.Embedding.subtype _)
              have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
              let u₁ : ({v}ᶜ : Set W) := U.min' hU_ne
              let u₂ : ({v}ᶜ : Set W) := U.max' hU_ne
              have hu₁_mem : u₁ ∈ U := U.min'_mem hU_ne
              have hu₂_mem : u₂ ∈ U := U.max'_mem hU_ne
              have hu_ne : u₁ ≠ u₂ := by
                obtain ⟨a, b, hab, hUab⟩ := Finset.card_eq_two.mp hc2
                intro heq
                have ha_le : u₁ ≤ a := U.min'_le a (hUab ▸ Finset.mem_insert_self a {b})
                have ha_ge : a ≤ u₂ := U.le_max' a (hUab ▸ Finset.mem_insert_self a {b})
                have hb_le : u₁ ≤ b := U.min'_le b (hUab ▸ by simp)
                have hb_ge : b ≤ u₂ := U.le_max' b (hUab ▸ by simp)
                rw [heq] at ha_le hb_le
                exact hab (le_antisymm (ha_ge.trans hb_le) (hb_ge.trans ha_le))
              have hu_lt : linV.lt u₁.1 u₂.1 :=
                @lt_of_le_of_ne ({v}ᶜ : Set W) _ u₁ u₂ (U.min'_le u₂ hu₂_mem) hu_ne
              have hU_pair : U = {u₁, u₂} := by
                apply Finset.eq_of_subset_of_card_le
                · intro z hz
                  rcases eq_or_ne z u₁ with rfl | hz₁
                  · simp
                  · rcases eq_or_ne z u₂ with rfl | hz₂
                    · simp
                    · obtain ⟨a', b', _, hUab⟩ := Finset.card_eq_two.mp hc2
                      have hm2 : ∀ t ∈ U, t = a' ∨ t = b' := fun t ht ↦ by
                        rw [hUab] at ht; simpa using ht
                      rcases hm2 u₁ hu₁_mem with h1 | h1 <;>
                        rcases hm2 u₂ hu₂_mem with h2 | h2 <;>
                        rcases hm2 z hz with h3 | h3 <;>
                        first
                        | exact (hu_ne (h1.trans h2.symm)).elim
                        | exact (hz₁ (h3.trans h1.symm)).elim
                        | exact (hz₂ (h3.trans h2.symm)).elim
                · rw [hc2, Finset.card_pair hu_ne]
              have hu₁_adj : H.Adj v u₁.1 := hall_adj u₁ hu₁_mem
              have hu₂_adj : H.Adj v u₂.1 := hall_adj u₂ hu₂_mem
              have hind12 : ¬ H.Adj u₁.1 u₂.1 :=
                hindU (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u₁, hu₁_mem, rfl⟩))
                  (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u₂, hu₂_mem, rfl⟩))
                  (Subtype.coe_ne_coe.mpr hu_ne)
              obtain ⟨linV', _, hu₁_min', hu₂_min'⟩ := exists_vertexLinearOrder_min_two hu_ne
              let AllF := {F : Set (Sym2 ({v}ᶜ : Set W)) //
                IsStarForestOn H' linV' ord' {u₁, u₂} F}
              let _ : Fintype AllF := Fintype.ofFinite _
              let isGood (F : AllF) : Prop :=
                IsStarTreeAt H linV ord v (liftStarTree v {u₁, u₂} F.1)
              let GoodF := Finset.univ.filter isGood
              let BadF := Finset.univ.filter fun F : AllF ↦ ¬ isGood F
              let fTerm (F : AllF) : ℂ :=
                x ^ F.1.ncard *
                  (Polynomial.aeval x
                    (H'.induce (rootedForestVerts {u₁, u₂} F.1)ᶜ).forestPolynomial /
                    Polynomial.aeval x H'.forestPolynomial)
              have hexp₂ :=
                aeval_forestPolynomial_eq_finsum_isStarForestOn H' linV' ord' {u₁, u₂} x
              rw [finsum_eq_sum_of_fintype] at hexp₂
              have hsum_all : (∑ F : AllF, fTerm F) = 1 := by
                dsimp only [fTerm]
                simp_rw [← mul_div_assoc]
                rw [← sum_div_eq, ← hexp₂, div_self hH'_nz]
              have hsplit_GB : (∑ F ∈ GoodF, fTerm F) + (∑ F ∈ BadF, fTerm F) = 1 := by
                rw [Finset.sum_filter_add_sum_filter_not Finset.univ isGood fTerm, hsum_all]
              let eqv₂ : {F : AllF // F ∈ GoodF} ≃
                  {T : Trees // T ∈ Finset.univ.filter (fun T ↦ rootNbhd T = U)} :=
                { toFun := fun F ↦
                    have hstT : IsStarTreeAt H linV ord v (liftStarTree v {u₁, u₂} F.1.1) :=
                      (Finset.mem_filter.mp F.2).2
                    have hncT : 1 ≤ (liftStarTree v {u₁, u₂} F.1.1).ncard := by
                      rw [ncard_liftStarTree, Set.ncard_pair hu_ne]; omega
                    ⟨⟨liftStarTree v {u₁, u₂} F.1.1, hstT, hncT⟩, Finset.mem_filter.mpr
                      ⟨Finset.mem_univ _, by
                        rw [hU_pair]; ext w; simp [rootNbhd, mem_liftStarTree_v_iff]⟩⟩
                  invFun := fun T ↦
                    let F₀ := {e : Sym2 ({v}ᶜ : Set W) | Sym2.map Subtype.val e ∈ T.1.1}
                    have hU_eq : {w : ({v}ᶜ : Set W) | s(v, w.1) ∈ T.1.1} = {u₁, u₂} := by
                      have hnb : rootNbhd (T.1 : Trees) = {u₁, u₂} :=
                        (Finset.mem_filter.mp T.2).2.trans hU_pair
                      ext w
                      have hw : s(v, w.1) ∈ T.1.1 ↔ w ∈ rootNbhd T.1 := by
                        simp only [rootNbhd, Finset.mem_filter, Finset.mem_univ, true_and]
                      rw [Set.mem_ofPred_eq, hw, hnb, Finset.mem_insert, Finset.mem_singleton]
                      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
                    have hT_eq : T.1.1 = liftStarTree v {u₁, u₂} F₀ := by
                      obtain ⟨heq, -⟩ := rootSplit_of_isRootedTreeAt T.1.2.1.isRootedTreeAt
                      rwa [hU_eq] at heq
                    have hstT : IsStarTreeAt H linV ord v (liftStarTree v {u₁, u₂} F₀) :=
                      hT_eq ▸ T.1.2.1
                    have hsf : IsStarForestOn H' linV' ord' {u₁, u₂} F₀ :=
                      (isStarForestOn_of_liftStarTree_pair ord hv_min hu_ne hu₁_adj hu₂_adj
                        hu₁_min' hu₂_min' hstT).2
                    ⟨⟨F₀, hsf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstT⟩⟩
                  left_inv := fun F ↦ by
                    apply Subtype.ext; apply Subtype.ext
                    exact preimage_liftStarTree {u₁, u₂} F.1.1
                  right_inv := fun T ↦ by
                    apply Subtype.ext; apply Subtype.ext
                    change liftStarTree v {u₁, u₂} {e | Sym2.map Subtype.val e ∈ T.1.1} = T.1.1
                    have hnb : rootNbhd (T.1 : Trees) = {u₁, u₂} :=
                      (Finset.mem_filter.mp T.2).2.trans hU_pair
                    have hU_eq : {w : ({v}ᶜ : Set W) | s(v, w.1) ∈ T.1.1} = {u₁, u₂} := by
                      ext w
                      have hw : s(v, w.1) ∈ T.1.1 ↔ w ∈ rootNbhd T.1 := by
                        simp only [rootNbhd, Finset.mem_filter, Finset.mem_univ, true_and]
                      rw [Set.mem_ofPred_eq, hw, hnb, Finset.mem_insert, Finset.mem_singleton]
                      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
                    obtain ⟨heq, -⟩ := rootSplit_of_isRootedTreeAt T.1.2.1.isRootedTreeAt
                    exact (hU_eq ▸ heq).symm }
              have hgood_sum :
                  (∑ T ∈ Finset.univ.filter (fun T : Trees ↦ rootNbhd T = U), term T) =
                  x ^ 2 * (1 - ∑ F ∈ BadF, fTerm F) := by
                rw [← Finset.sum_coe_sort (Finset.univ.filter fun T : Trees ↦ rootNbhd T = U),
                  ← eqv₂.sum_comp]
                have hterm₂ : ∀ F : {F : AllF // F ∈ GoodF},
                    term (eqv₂ F).1 = x ^ 2 * fTerm F.1 := fun F ↦ by
                  have hstT : IsStarTreeAt H linV ord v (liftStarTree v {u₁, u₂} F.1.1) :=
                    (Finset.mem_filter.mp F.2).2
                  have hrfF := (isStarForestOn_of_liftStarTree_pair ord hv_min hu_ne
                    hu₁_adj hu₂_adj hu₁_min' hu₂_min' hstT).1
                  have hU_adj : ∀ w ∈ ({u₁, u₂} : Set ({v}ᶜ : Set W)), H.Adj v w.1 := by
                    rintro w (hw₁ | hw₂)
                    · rw [hw₁]; exact hu₁_adj
                    · rw [Set.mem_singleton_iff.mp hw₂]; exact hu₂_adj
                  have hiso := (induceComplLiftIso H hU_adj hrfF).forestPolynomial_eq
                  have heqv₂ : (eqv₂ F).1.1 = liftStarTree v {u₁, u₂} F.1.1 := rfl
                  dsimp only [term, fTerm]
                  rw [heqv₂, ncard_liftStarTree, Set.ncard_pair hu_ne, pow_add, hiso, mul_assoc]
                simp_rw [hterm₂, ← Finset.mul_sum, Finset.sum_coe_sort GoodF fTerm]
                congr 1; exact eq_sub_of_add_eq hsplit_GB
              rw [hgood_sum, mul_sub, mul_one]
              have hbad_norm : ‖x ^ 2 * ∑ F ∈ BadF, fTerm F‖ ≤ y ^ 2 * (q * (q - 1)) := by
                rw [norm_mul, norm_pow]
                let Nontriv₂ := {F : Set (Sym2 ({v}ᶜ : Set W)) //
                  IsStarForestOn H' linV' ord' {u₁, u₂} F ∧
                    ∃ w, (SimpleGraph.fromEdgeSet F).Adj u₂ w}
                let _ : Fintype Nontriv₂ := Fintype.ofFinite _
                have hbad_to_nt : ∀ F : {F : AllF // F ∈ BadF},
                    ∃ w, (SimpleGraph.fromEdgeSet F.1.1).Adj u₂ w := fun F ↦
                  (bad_starForestOn_pair_structure hv_min hu_lt hu₁_adj hu₂_adj hind12
                    hu₁_min' hu₂_min' F.1.2 (Finset.mem_filter.mp F.2).2).1
                let embBad : {F : AllF // F ∈ BadF} ↪ Nontriv₂ :=
                  ⟨fun F ↦ ⟨F.1.1, F.1.2, hbad_to_nt F⟩,
                    fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : Nontriv₂ ↦ z.1) h))⟩
                have hterm_bad_le : ∀ F ∈ BadF,
                    ‖x‖ ^ 2 * ‖fTerm F‖ ≤ y ^ 2 * y ^ F.1.ncard := by
                  intro F _
                  dsimp only [fTerm]
                  rw [norm_mul, norm_pow]
                  have hnc_le : (rootedForestVerts {u₁, u₂} F.1).ncard ≤ F.1.ncard + 2 := by
                    simpa [Set.ncard_pair hu_ne] using F.2.ncard_rootedForestVerts_le
                  have h1_le_inv : 1 ≤ 1 / (1 - a) :=
                    (one_le_div h1a_pos).mpr (by linarith)
                  have hrat_le :
                      ‖Polynomial.aeval x
                          (H'.induce (rootedForestVerts {u₁, u₂} F.1)ᶜ).forestPolynomial /
                        Polynomial.aeval x H'.forestPolynomial‖ ≤
                      (1 / (1 - a)) ^ (F.1.ncard + 2) :=
                    (htel (rootedForestVerts {u₁, u₂} F.1)).trans
                      (pow_le_pow_right₀ h1_le_inv hnc_le)
                  calc ‖x‖ ^ 2 * (‖x‖ ^ F.1.ncard *
                        ‖Polynomial.aeval x
                            (H'.induce (rootedForestVerts {u₁, u₂} F.1)ᶜ).forestPolynomial /
                          Polynomial.aeval x H'.forestPolynomial‖)
                      ≤ ‖x‖ ^ 2 * (‖x‖ ^ F.1.ncard * (1 / (1 - a)) ^ (F.1.ncard + 2)) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_left hrat_le (pow_nonneg (norm_nonneg x) _))
                          (sq_nonneg _)
                    _ = y ^ 2 * y ^ F.1.ncard := by
                        dsimp only [y]
                        simp only [div_eq_mul_inv, one_mul, mul_pow, pow_add]
                        ring
                have hsum_bad_y : (∑ F ∈ BadF, y ^ F.1.ncard) ≤
                    stableRootedTreeGenFun H' u₁ y * (stableRootedTreeGenFun H' u₂ y - 1) := by
                  rw [← Finset.sum_coe_sort BadF]
                  calc (∑ F : {F : AllF // F ∈ BadF}, y ^ (embBad F).1.ncard)
                      = ∑ F ∈ Finset.univ.map embBad, y ^ F.1.ncard :=
                          (Finset.sum_map Finset.univ embBad fun F ↦ y ^ F.1.ncard).symm
                    _ ≤ ∑ F : Nontriv₂, y ^ F.1.ncard :=
                          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                            fun _ _ _ ↦ pow_nonneg hy_nonneg _
                    _ ≤ stableRootedTreeGenFun H' u₁ y *
                          (stableRootedTreeGenFun H' u₂ y - 1) := by
                          rw [← finsum_eq_sum_of_fintype]
                          exact finsum_isStarForestOn_pair_nontrivial_right_le
                            H' linV' ord' hu_ne hy_nonneg
                have hS₁_le : stableRootedTreeGenFun H' u₁ y ≤ q :=
                  (stableRootedTreeGenFun_mono H' u₁ hy_nonneg hy_le).trans
                    (stableRootedTreeGenFun_le H' hΔ_pos hmax' hcf' u₁ hb.le)
                have hS₂_le : stableRootedTreeGenFun H' u₂ y ≤ q :=
                  (stableRootedTreeGenFun_mono H' u₂ hy_nonneg hy_le).trans
                    (stableRootedTreeGenFun_le H' hΔ_pos hmax' hcf' u₂ hb.le)
                have hS₂_ge1 : 1 ≤ stableRootedTreeGenFun H' u₂ y :=
                  one_le_stableRootedTreeGenFun H' u₂ hy_nonneg
                have hprod_q : stableRootedTreeGenFun H' u₁ y *
                    (stableRootedTreeGenFun H' u₂ y - 1) ≤ q * (q - 1) :=
                  mul_le_mul hS₁_le (by linarith) (by linarith) hq_pos.le
                calc ‖x‖ ^ 2 * ‖∑ F ∈ BadF, fTerm F‖
                    ≤ ‖x‖ ^ 2 * ∑ F ∈ BadF, ‖fTerm F‖ :=
                        mul_le_mul_of_nonneg_left (norm_sum_le BadF fTerm) (sq_nonneg _)
                  _ = ∑ F ∈ BadF, ‖x‖ ^ 2 * ‖fTerm F‖ := Finset.mul_sum _ _ _
                  _ ≤ ∑ F ∈ BadF, y ^ 2 * y ^ F.1.ncard := Finset.sum_le_sum hterm_bad_le
                  _ = y ^ 2 * ∑ F ∈ BadF, y ^ F.1.ncard := (Finset.mul_sum _ _ _).symm
                  _ ≤ y ^ 2 * (q * (q - 1)) :=
                        mul_le_mul_of_nonneg_left (hsum_bad_y.trans hprod_q) (sq_nonneg _)
              exact (norm_sub_le (x ^ 2) _).trans (by rw [norm_pow]; linarith)
            have hcard₁ : (Indep₁.card : ℝ) ≤ (Δ : ℝ) := by
              let nbhdSub : Finset ({v}ᶜ : Set W) :=
                Finset.univ.filter fun u : ({v}ᶜ : Set W) ↦ H.Adj v u.1
              have hsub₁ : Indep₁ ⊆ nbhdSub.image fun u ↦ ({u} : Finset ({v}ᶜ : Set W)) := by
                intro U hUm
                obtain ⟨hall_adj, _, hc1⟩ := (Finset.mem_filter.mp hUm).2
                obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
                exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ u, hall_adj u (Finset.mem_singleton_self u)⟩, rfl⟩
              have hnb_le : nbhdSub.card ≤ (H.neighborFinset v).card := by
                let embN : {u : ({v}ᶜ : Set W) // u ∈ nbhdSub} ↪ H.neighborFinset v :=
                  ⟨fun u ↦ ⟨u.1.1, (H.mem_neighborFinset v u.1.1).mpr
                      (Finset.mem_filter.mp u.2).2⟩,
                    fun a b h ↦ Subtype.ext (Subtype.ext
                      (congrArg (fun z : H.neighborFinset v ↦ (z : W)) h))⟩
                have hc := Fintype.card_le_of_injective embN embN.injective
                rwa [Fintype.card_coe, Fintype.card_coe] at hc
              have hle := (Finset.card_le_card hsub₁).trans
                (Finset.card_image_le.trans hnb_le)
              rw [H.card_neighborFinset_eq_degree] at hle
              exact_mod_cast hle.trans ((H.degree_le_maxDegree v).trans hmaxH)
            have hcard₂ : (Indep₂.card : ℝ) ≤ (Δ : ℝ) ^ 2 / 4 := by
              let mapSet : Finset ({v}ᶜ : Set W) → Finset W :=
                fun U ↦ U.map ⟨Subtype.val, Subtype.val_injective⟩
              have hmap_inj : Set.InjOn mapSet (Indep₂ : Set _) := fun U₁ _ U₂ _ h ↦ by
                ext w
                have := Finset.ext_iff.mp h w.1
                simpa [mapSet] using this
              have h𝒜 := card_le_quarter_sq_of_forall_indepSet_two_neighborSet hcfH (v := v)
                (𝒜 := Indep₂.image mapSet) fun U' hU' ↦ by
                  obtain ⟨U, hUm, rfl⟩ := Finset.mem_image.mp hU'
                  obtain ⟨hall_adj, hindU, hc2⟩ := (Finset.mem_filter.mp hUm).2
                  refine ⟨?_, hindU, by simpa [mapSet] using hc2⟩
                  intro z hz
                  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz)
                  exact hall_adj u hu
              rw [Finset.card_image_of_injOn hmap_inj] at h𝒜
              have hdeg : (H.degree v : ℝ) ≤ (Δ : ℝ) :=
                by exact_mod_cast (H.degree_le_maxDegree v).trans hmaxH
              exact h𝒜.trans (by nlinarith)
            have hx_le : ‖x‖ ≤ b * (1 - a) / (q * (Δ : ℝ)) := by
              simpa [clawFreeBoundF_def, q, div_div] using hx
            have hsum₁_le : ‖∑ U ∈ Indep₁,
                ∑ T ∈ Finset.univ.filter (fun T : Trees ↦ rootNbhd T = U), term T‖ ≤
                b * (1 - a) / q := by
              rw [Finset.sum_congr rfl hfiber₁, Finset.sum_const, nsmul_eq_mul, norm_mul,
                Complex.norm_natCast]
              calc (Indep₁.card : ℝ) * ‖x‖
                  ≤ (Δ : ℝ) * (b * (1 - a) / (q * (Δ : ℝ))) :=
                      mul_le_mul hcard₁ hx_le (norm_nonneg x) hΔ_real_pos.le
                _ = b * (1 - a) / q := by field_simp
            have hsum₂_le : ‖∑ U ∈ Indep₂,
                ∑ T ∈ Finset.univ.filter (fun T : Trees ↦ rootNbhd T = U), term T‖ ≤
                (b * (1 - a) / (2 + 2 * b + b ^ 2 / 2)) ^ 2 +
                  b ^ 2 / 4 * (1 - 1 / q) := by
              have hsingle_le : ‖x‖ ^ 2 + y ^ 2 * (q * (q - 1)) ≤
                  (b * (1 - a) / (q * (Δ : ℝ))) ^ 2 +
                    (b / (q * (Δ : ℝ))) ^ 2 * (q * (q - 1)) := by
                have h1 : ‖x‖ ^ 2 ≤ (b * (1 - a) / (q * (Δ : ℝ))) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg x) hx_le 2
                have h2 : y ^ 2 ≤ (b / (q * (Δ : ℝ))) ^ 2 :=
                  pow_le_pow_left₀ hy_nonneg hy_le 2
                have h3 : 0 ≤ q * (q - 1) := mul_nonneg hq_pos.le (by linarith)
                exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 h3)
              have hrhs_pos : 0 ≤ (b * (1 - a) / (q * (Δ : ℝ))) ^ 2 +
                  (b / (q * (Δ : ℝ))) ^ 2 * (q * (q - 1)) :=
                add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
                  (mul_nonneg hq_pos.le (by linarith)))
              calc ‖∑ U ∈ Indep₂,
                    ∑ T ∈ Finset.univ.filter (fun T : Trees ↦ rootNbhd T = U), term T‖
                  ≤ ∑ U ∈ Indep₂,
                      ‖∑ T ∈ Finset.univ.filter (fun T : Trees ↦ rootNbhd T = U), term T‖ :=
                        norm_sum_le _ _
                _ ≤ ∑ _U ∈ Indep₂,
                      ((b * (1 - a) / (q * (Δ : ℝ))) ^ 2 +
                        (b / (q * (Δ : ℝ))) ^ 2 * (q * (q - 1))) :=
                        Finset.sum_le_sum fun U hU ↦ (hfiber₂ U hU).trans hsingle_le
                _ = (Indep₂.card : ℝ) *
                      ((b * (1 - a) / (q * (Δ : ℝ))) ^ 2 +
                        (b / (q * (Δ : ℝ))) ^ 2 * (q * (q - 1))) := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ((Δ : ℝ) ^ 2 / 4) *
                      ((b * (1 - a) / (q * (Δ : ℝ))) ^ 2 +
                        (b / (q * (Δ : ℝ))) ^ 2 * (q * (q - 1))) :=
                        mul_le_mul_of_nonneg_right hcard₂ hrhs_pos
                _ = (b * (1 - a) / (2 + 2 * b + b ^ 2 / 2)) ^ 2 +
                      b ^ 2 / 4 * (1 - 1 / q) := by
                        have h2q : 2 + 2 * b + b ^ 2 / 2 = 2 * q := by dsimp [q]; ring
                        rw [h2q]; field_simp; ring
            rw [hdiff_eq]
            exact (norm_add_le _ _).trans
              ((add_le_add hsum₁_le hsum₂_le).trans (by
                rw [← add_assoc]; exact (show clawFreeBoundH a b ≤ a from hbound.le)))
          refine ⟨?_, fun v ↦ (hratio v).2⟩
          intro hH0
          obtain ⟨v₀⟩ := hneW
          obtain ⟨hH'_nz, hle_a⟩ := hratio v₀
          rw [hH0, zero_div, zero_sub, norm_neg, norm_one] at hle_a
          linarith
    exact (hmain (Fintype.card V) G le_rfl hcf hmax).1

/-- **Uniform $3.81 \Delta(G)$ chromatic-root bound for claw-free graphs**: for every finite
claw-free graph `G` and every complex root `z : ℂ` of `G.chromaticPolynomial`,
`‖z‖ ≤ 3.81 * G.maxDegree`. -/
theorem norm_le_of_isClawFree_of_aeval_chromaticPolynomial_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.IsClawFree) {z : ℂ}
    (hz : Polynomial.aeval z G.chromaticPolynomial = 0) :
    ‖z‖ ≤ 3.81 * (G.maxDegree : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le G.maxDegree) with hdeg0 | hdeg_pos
  · have hmax0 : G.maxDegree = 0 := hdeg0.symm
    have hbot : G = ⊥ := by
      ext u w; simp only [bot_adj, iff_false]
      intro hadj
      have hm : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hadj
      have hpos := Finset.card_pos.mpr ⟨w, hm⟩
      have hle := G.degree_le_maxDegree u
      rw [G.card_neighborFinset_eq_degree] at hpos; omega
    subst hbot
    rw [chromaticPolynomial_bot_natCard, map_pow, Polynomial.aeval_X] at hz
    have hz0 : z = 0 := by
      generalize Nat.card V = n at hz
      induction n with
      | zero => rw [pow_zero] at hz; exact absurd hz one_ne_zero
      | succ n ih => rw [pow_succ] at hz; exact (mul_eq_zero.mp hz).elim ih id
    rw [hz0, hmax0]; simp
  · by_contra! hgt
    have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast hdeg_pos
    have hrhs_pos : 0 < 3.81 * (G.maxDegree : ℝ) := by positivity
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hrhs_pos.trans hgt)
    have hf0 : Polynomial.aeval (-1 / z) G.forestPolynomial = 0 :=
      (G.aeval_chromaticPolynomial_eq_zero_iff hz_ne).mp hz
    have ha0 : (0 : ℝ) < 377 / 1000 := by norm_num
    have ha1 : (377 / 1000 : ℝ) < 1 := by norm_num
    have hb0 : (0 : ℝ) < 865 / 1000 := by norm_num
    have hcert_H : clawFreeBoundH (377 / 1000) (865 / 1000) < 377 / 1000 := by
      rw [clawFreeBoundH_def]; norm_num
    have hcert_F : (1 : ℝ) / 3.81 ≤ clawFreeBoundF (377 / 1000) (865 / 1000) := by
      rw [clawFreeBoundF_def]; norm_num
    have hw_norm : ‖(-1 / z : ℂ)‖ ≤
        clawFreeBoundF (377 / 1000) (865 / 1000) / (G.maxDegree : ℝ) := by
      rw [norm_div, norm_neg, norm_one]
      calc 1 / ‖z‖ ≤ 1 / (3.81 * (G.maxDegree : ℝ)) :=
            div_le_div_of_nonneg_left zero_le_one hrhs_pos hgt.le
        _ = (1 / 3.81) / (G.maxDegree : ℝ) := by ring
        _ ≤ clawFreeBoundF (377 / 1000) (865 / 1000) / (G.maxDegree : ℝ) :=
            div_le_div_of_nonneg_right hcert_F hΔ_pos.le
    exact forestPolynomial_aeval_ne_zero_of_isClawFree G ha0 ha1 hb0 hcert_H G.maxDegree hcf
      le_rfl hw_norm hf0

/-- Non-vacuity witness on $K_3 = \mathrm{completeGraph}\ (\mathrm{Fin}\ 3)$: $K_3$ is claw-free of
maximum degree `2`, has complex chromatic root `z = 2` satisfying `‖(2 : ℂ)‖ ≤ 3.81 * 2`, and has
non-vanishing forest polynomial inside the zero-free disk at `x = 1 / 8`. -/
theorem completeGraph_fin_three_clawFree_chromatic_root_witness :
    (completeGraph (Fin 3)).IsClawFree ∧
      (completeGraph (Fin 3)).maxDegree = 2 ∧
      Polynomial.aeval (2 : ℂ) (completeGraph (Fin 3)).chromaticPolynomial = 0 ∧
      ‖(2 : ℂ)‖ ≤ 3.81 * ((completeGraph (Fin 3)).maxDegree : ℝ) ∧
      Polynomial.aeval (1 / 8 : ℂ) (completeGraph (Fin 3)).forestPolynomial ≠ 0 := by
  have hcf : (completeGraph (Fin 3)).IsClawFree := by
    intro v t ht hnt
    have hsub : t ⊆ (completeGraph (Fin 3)).neighborFinset v := fun u hu ↦
      ((completeGraph (Fin 3)).mem_neighborFinset v u).mpr (ht hu)
    have hle : t.card ≤ 2 := (Finset.card_le_card hsub).trans (by fin_cases v <;> decide)
    rw [hnt.2] at hle; omega
  have hmax : (completeGraph (Fin 3)).maxDegree = 2 := by
    apply le_antisymm
    · refine maxDegree_le_of_forall_degree_le _ 2 fun v ↦ ?_
      fin_cases v <;> decide
    · exact le_trans (by decide : 2 ≤ (completeGraph (Fin 3)).degree 0)
        ((completeGraph (Fin 3)).degree_le_maxDegree 0)
  have hroot : Polynomial.aeval (2 : ℂ) (completeGraph (Fin 3)).chromaticPolynomial = 0 := by
    rw [chromaticPolynomial_completeGraph_fin_three]
    simp only [map_mul, map_sub, Polynomial.aeval_X, map_one, map_ofNat]
    norm_num
  refine ⟨hcf, hmax, hroot,
    norm_le_of_isClawFree_of_aeval_chromaticPolynomial_eq_zero _ hcf hroot, ?_⟩
  refine forestPolynomial_aeval_ne_zero_of_isClawFree (completeGraph (Fin 3))
    (a := 377 / 1000) (b := 865 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (by rw [clawFreeBoundH_def]; norm_num) 2 hcf hmax.le ?_
  rw [clawFreeBoundF_def]; norm_num

end ClawFreeZeroFreeAndMainBound

end Papers.arxiv_2505_04366
