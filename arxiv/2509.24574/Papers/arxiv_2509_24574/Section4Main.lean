module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Shaobin Tan, Qing Wang,
   "Whittaker modules over the loop Virasoro algebra", arXiv:2509.24574,
   https://arxiv.org/abs/2509.24574. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24574.Section4
import Papers.arxiv_2509_24574.Section4PBW

/-!
# Irreducibility Criterion for Universal Whittaker Modules over $\mathfrak{g}$ (Section 4)

Formalization of the PBW support estimates, irreducibility criterion, and annihilator Whittaker
vectors in Section 4 of:

* Zhiqiang Li, Shaobin Tan, Qing Wang, *Whittaker modules over the loop Virasoro algebra*,
  `arXiv:2509.24574v1`.

## Main Results

* `shiftNegOne_smul_pbwBasis_pos` (**Lemma 4.3**): leading PBW term and
  mode-support escape for $(\mathrm{D}(-1, k) - \varphi(t^k)) \cdot u$ when $r_n > 0$.
* `shiftNegOne_smul_pbwBasis_zero` (**Lemma 4.4**): splitting
  $(\mathrm{D}(-1, k) - \varphi(t^k)) \cdot u = u_1 + u_2$ and support estimates when $r_n = 0$.
* `eq_zero_or_degSet_eq_singleton_zero_of_mem_whittakerSpace` (**Proposition 4.5**): every PBW
  basis vector in the support of a Whittaker vector in
  $W(\mathfrak{g}_{-1}, \varphi)_\varphi$ is either $0$ or has $\mathcal{D}_{\mathrm{set}} = \{0\}$.
* `whittakerSpace_le_span_of_not_mem_expPolySubmodule` (**Proposition 4.6**): if $\varphi \notin
  \mathcal{E}$, then
  $W(\mathfrak{g}_{-1}, \varphi)_\varphi \subseteq \mathbb{C} v_\varphi$.
* `isIrreducible_universalWhittakerModule_gNegOne_iff` and
  `isSimpleModule_universalWhittakerModule_gNegOne_iff` (**Theorem 4.1**): $W(\mathfrak{g}_{-1},
  \varphi)$ is irreducible if and only if
  $\varphi \notin \mathcal{E}$.
* `prod_DPoly_mem_whittakerSpace_gNegOne` (**Proposition 4.7**): for
  $f_1, \dots, f_s \in \mathrm{Ann}(\varphi)$,
  $\prod_{i=1}^s \mathrm{D}(0, f_i) v_\varphi \in W(\mathfrak{g}_{-1}, \varphi)_\varphi$.
-/

public section

namespace Papers.arxiv_2509_24574

open LieAlgebra LieModule UniversalEnvelopingAlgebra TauCeti.UniversalEnvelopingAlgebra
  LaurentPolynomial
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev MMode := PBWMode GeZeroDeg

private noncomputable abbrev gMon (w : List MMode) : UniversalEnvelopingAlgebra ℂ LoopWitt :=
  pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt)) w

private lemma gMon_cons (i : MMode) (w : List MMode) :
    gMon (i :: w) = UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis i : LoopWitt) * gMon w :=
  pbwMonomial_cons _ _ _ i w

private lemma gMon_append (w₁ w₂ : List MMode) : gMon (w₁ ++ w₂) = gMon w₁ * gMon w₂ :=
  pbwMonomial_append _ _ _ w₁ w₂

private noncomputable abbrev vGen (φ : WhittakerFunction gNegOne) := whittakerGen gNegOne φ

private noncomputable abbrev gPBW (φ : WhittakerFunction gNegOne) := gNegOnePBWBasis φ

private noncomputable abbrev gRep (φ : WhittakerFunction gNegOne) := (gNegOnePBWBasis φ).repr

/-! ### 3. Leading-Term and Mode-Support Lemmas (Lemmas 4.3 and 4.4) -/

private lemma listLexGt_of_pairwise_ge_of_count_lt {ι : Type*} [LinearOrder ι] :
    ∀ {l₁ l₂ : List ι}, l₁.length = l₂.length →
      l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) →
      ∀ (t : ι), (∀ z > t, l₁.count z = l₂.count z) → l₂.count t < l₁.count t →
        listLexGt l₁ l₂
  | [], [], _, _, _, _, _, ht_lt => by simp at ht_lt
  | x :: xs, y :: ys, hlen, hp₁, hp₂, t, hgt_eq, ht_lt => by
    have hlen' : xs.length = ys.length := Nat.succ.inj hlen
    have hxs : xs.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hp₁).2
    have hys : ys.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hp₂).2
    rcases lt_trichotomy y x with hyx | hxy | hxy
    · exact Or.inl hyx
    · refine Or.inr ⟨hxy.symm, listLexGt_of_pairwise_ge_of_count_lt hlen' hxs hys t ?_ ?_⟩
      · intro z hz; have h1 := hgt_eq z hz
        simp only [List.count_cons, beq_iff_eq, hxy] at h1; omega
      · simp only [List.count_cons, beq_iff_eq, hxy] at ht_lt; omega
    · exfalso
      have hx_lt_y : ∀ a ∈ x :: xs, a < y := by
        intro a ha; rcases List.mem_cons.mp ha with rfl | haxs
        · exact hxy
        · exact lt_of_le_of_lt ((List.pairwise_cons.mp hp₁).1 a haxs) hxy
      by_cases hty : t < y
      · have h1 := hgt_eq y hty
        have hc0 : (x :: xs).count y = 0 :=
          List.count_eq_zero.mpr fun hy ↦ lt_irrefl y (hx_lt_y y hy)
        simp [hc0] at h1
      · have hyt : y ≤ t := le_of_not_gt hty
        have hc0 : (x :: xs).count t = 0 :=
          List.count_eq_zero.mpr fun ht ↦ not_lt_of_ge hyt (hx_lt_y t ht)
        omega

private lemma count_degSeq_eq_lthAt (α : MMode →₀ ℕ) (r : GeZeroDeg) :
    (degSeq α).count r = lthAt α r := by
  have hcnt : ∀ g : MMode →₀ ℕ,
      (degSeq g).count r = Multiset.count r (g.toMultiset.map PBWMode.deg) := fun g ↦ by
    rw [show (degSeq g).count r = Multiset.count r (degSeq g : Multiset GeZeroDeg) by
      convert (Multiset.coe_count r (degSeq g)).symm, degSeq_def, ← Multiset.map_coe,
      Multiset.sort_eq]
  rw [hcnt]
  induction α using Finsupp.induction with
  | zero => simp [lthAt_def]
  | single_add a n f ha hn ih =>
    rw [map_add, Multiset.map_add, Multiset.count_add, lthAt_add, lthAt_single,
      Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.map_singleton,
      Multiset.count_nsmul, Multiset.count_singleton, ih]
    simp [eq_comm]

private lemma degSeq_pairwise_ge (α : MMode →₀ ℕ) : (degSeq α).Pairwise (· ≥ ·) := by
  rw [degSeq_def, List.pairwise_map]
  refine (Multiset.pairwise_sort _ (· ≤ ·)).imp fun {a b} hab ↦ ?_
  rcases hab with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq.symm

private lemma listLexGt_map_mode_of_map_deg_eq :
    ∀ {l₁ l₂ : List MMode}, l₁.map PBWMode.deg = l₂.map PBWMode.deg →
      listLexGt (l₁.map OrderDual.toDual) (l₂.map OrderDual.toDual) →
      listLexGt (l₁.map PBWMode.mode) (l₂.map PBWMode.mode)
  | x :: xs, y :: ys, hdeg, hlex => by
    simp only [List.map_cons, List.cons.injEq] at hdeg
    rcases hlex with hlt | ⟨heq, hrest⟩
    · have hlt' : x < y := OrderDual.toDual_lt_toDual.mp hlt
      rcases hlt' with hdeg_lt | ⟨_, hmode_lt⟩
      · exact absurd hdeg.1 (ne_of_gt hdeg_lt)
      · exact Or.inl hmode_lt
    · obtain rfl := OrderDual.toDual.injective heq
      exact Or.inr ⟨rfl, listLexGt_map_mode_of_map_deg_eq hdeg.2 hrest⟩

private lemma pbwGt_single_sub_add_of_lt {α : MMode →₀ ℕ} {pLast y pNew y' : MMode}
    (hpLast : pLast ∈ α.support) (hy : y ∈ α.support) (hylt : y < pLast)
    (hpNew_deg : pNew.deg.1 = pLast.deg.1 - 1) (hy'_deg : y'.deg.1 = y.deg.1 - 1) :
    pbwGt (α - Finsupp.single pLast 1 + Finsupp.single pNew 1)
      (α - Finsupp.single y 1 + Finsupp.single y' 1) := by
  let α₁ := α - Finsupp.single pLast 1 + Finsupp.single pNew 1
  let γ := α - Finsupp.single y 1 + Finsupp.single y' 1
  have hpLast_le : Finsupp.single pLast 1 ≤ α := single_le_of_mem_support hpLast
  have hy_le : Finsupp.single y 1 ≤ α := single_le_of_mem_support hy
  have hlth₁ : lth α₁ = lth α := lth_single_sub_add hpLast
  have hlth₂ : lth γ = lth α := lth_single_sub_add hy
  have hlthAt_sub : ∀ (q : MMode) (hq : Finsupp.single q 1 ≤ α) (r : GeZeroDeg),
      lthAt (α - Finsupp.single q 1) r = lthAt α r - if q.deg = r then 1 else 0 := by
    intro q hq r; have hadd := lthAt_add (α - Finsupp.single q 1) (Finsupp.single q 1) r
    rw [tsub_add_cancel_of_le hq, lthAt_single] at hadd; omega
  rcases hylt with hdeg_lt | ⟨hdeg_eq, hmode_lt⟩
  · refine Or.inr (Or.inl ⟨hlth₁.trans hlth₂.symm, ?_⟩)
    refine listLexGt_of_pairwise_ge_of_count_lt
      (by simp only [length_degSeq]; exact hlth₁.trans hlth₂.symm)
      (degSeq_pairwise_ge α₁) (degSeq_pairwise_ge γ) y.deg ?_ ?_
    · intro z hz
      have hzr : y.deg.1 < z.1 := hz
      have hlt_deg : pLast.deg.1 < y.deg.1 := hdeg_lt
      simp only [count_degSeq_eq_lthAt, lthAt_add, lthAt_single,
        hlthAt_sub pLast hpLast_le, hlthAt_sub y hy_le]
      have h1 : pLast.deg ≠ z := fun h ↦ by have := congrArg Subtype.val h; omega
      have h2 : pNew.deg ≠ z := fun h ↦ by have := congrArg Subtype.val h; omega
      have h3 : y.deg ≠ z := fun h ↦ by have := congrArg Subtype.val h; omega
      have h4 : y'.deg ≠ z := fun h ↦ by have := congrArg Subtype.val h; omega
      simp [h1, h2, h3, h4]
    · have hlt_deg : pLast.deg.1 < y.deg.1 := hdeg_lt
      have hy_dpos : 0 < y.deg.1 := by have := pLast.deg.2; omega
      simp only [count_degSeq_eq_lthAt, lthAt_add, lthAt_single,
        hlthAt_sub pLast hpLast_le, hlthAt_sub y hy_le, ↓reduceIte]
      have h1 : pLast.deg ≠ y.deg := ne_of_lt hdeg_lt
      have h2 : pNew.deg ≠ y.deg := fun h ↦ by have := congrArg Subtype.val h; omega
      have h3 : y'.deg ≠ y.deg := fun h ↦ by have := congrArg Subtype.val h; omega
      have hy_pos : 1 ≤ lthAt α y.deg := by
        have := lthAt_add (α - Finsupp.single y 1) (Finsupp.single y 1) y.deg
        rw [tsub_add_cancel_of_le hy_le, lthAt_single] at this; simp at this; omega
      simp only [h1, h2, h3, ↓reduceIte]; omega
  · have hy_eq_d : y.deg.1 = pLast.deg.1 := congrArg Subtype.val hdeg_eq
    have hpN_eq_y' : pNew.deg = y'.deg :=
      Subtype.ext (hpNew_deg.trans ((congrArg (· - 1) hy_eq_d.symm).trans hy'_deg.symm))
    have hdeg_eq_seq : degSeq α₁ = degSeq γ := by
      refine List.map_injective_iff.mpr OrderDual.toDual.injective (pairwise_perm_eq_ordered
        ((degSeq_pairwise_ge α₁).map OrderDual.toDual
          fun _ _ hab ↦ OrderDual.toDual_le_toDual.mpr hab)
        ((degSeq_pairwise_ge γ).map OrderDual.toDual
          fun _ _ hab ↦ OrderDual.toDual_le_toDual.mpr hab) ?_)
      refine List.perm_iff_count.mpr fun r ↦ ?_
      have hr_eq : r = OrderDual.toDual (OrderDual.ofDual r) := rfl
      rw [hr_eq, List.count_map_of_injective _ OrderDual.toDual OrderDual.toDual.injective,
        List.count_map_of_injective _ OrderDual.toDual OrderDual.toDual.injective]
      simp only [count_degSeq_eq_lthAt, α₁, γ, lthAt_add, lthAt_single,
        hlthAt_sub pLast hpLast_le, hlthAt_sub y hy_le, hdeg_eq, hpN_eq_y']
    let l₁ := α₁.toMultiset.sort (· ≤ ·)
    let l₂ := γ.toMultiset.sort (· ≤ ·)
    have hcount_l : ∀ (δ : MMode →₀ ℕ) (q : MMode),
        (δ.toMultiset.sort (· ≤ ·)).count q = δ q := fun δ q ↦ by
      rw [← Multiset.coe_count, Multiset.sort_eq]
      exact Finsupp.count_toMultiset δ q
    have hcount_dual : ∀ {inst : DecidableEq MModeᵒᵈ} (l : List MMode) (w : MModeᵒᵈ),
        @List.count MModeᵒᵈ (@instBEqOfDecidableEq MModeᵒᵈ inst) w (l.map OrderDual.toDual) =
          l.count (OrderDual.ofDual w) := by
      intro inst l w; induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.map_cons, List.count_cons, beq_iff_eq]
        have hiff : (OrderDual.toDual a = w) ↔ (a = OrderDual.ofDual w) :=
          ⟨fun h ↦ by subst h; rfl, fun h ↦ by subst h; rfl⟩
        split_ifs <;> simp_all
    have hp0 : 0 ≤ pLast.deg.1 := pLast.deg.2
    have hy_pos : 0 < y.deg.1 := by have := pNew.deg.2; omega
    have hlex_dual : listLexGt (l₁.map OrderDual.toDual) (l₂.map OrderDual.toDual) := by
      refine listLexGt_of_pairwise_ge_of_count_lt
        (by simp only [List.length_map]
            rw [Multiset.length_sort, Multiset.length_sort, Finsupp.card_toMultiset_eq_degree,
              Finsupp.card_toMultiset_eq_degree]; exact hlth₁.trans hlth₂.symm)
        ((Multiset.pairwise_sort _ (· ≤ ·)).map OrderDual.toDual
          fun _ _ hab ↦ OrderDual.toDual_le_toDual.mpr hab)
        ((Multiset.pairwise_sort _ (· ≤ ·)).map OrderDual.toDual
          fun _ _ hab ↦ OrderDual.toDual_le_toDual.mpr hab)
        (OrderDual.toDual y) ?_ ?_
      · intro z hz
        have hzy_lt : OrderDual.ofDual z < y := OrderDual.toDual_lt_toDual.mp hz
        rw [hcount_dual, hcount_dual]
        dsimp only [l₁, l₂]; rw [hcount_l, hcount_l]
        have hzy : OrderDual.ofDual z ≠ y := ne_of_lt hzy_lt
        have hzpL : OrderDual.ofDual z ≠ pLast :=
          ne_of_lt (lt_trans hzy_lt (Or.inr ⟨hdeg_eq, hmode_lt⟩))
        have hzpN : OrderDual.ofDual z ≠ pNew :=
          ne_of_lt (lt_trans hzy_lt (Or.inl (by change pNew.deg.1 < y.deg.1; omega)))
        have hzy' : OrderDual.ofDual z ≠ y' :=
          ne_of_lt (lt_trans hzy_lt (Or.inl (by change y'.deg.1 < y.deg.1; omega)))
        simp [α₁, γ, Finsupp.add_apply, hzy, hzpL, hzpN, hzy']
      · rw [hcount_dual, hcount_dual]
        dsimp only [l₁, l₂]; rw [hcount_l, hcount_l]
        have hypL : y ≠ pLast := ne_of_lt (Or.inr ⟨hdeg_eq, hmode_lt⟩)
        have hypN : y ≠ pNew := fun h ↦ by
          have := congrArg Subtype.val (congrArg PBWMode.deg h); omega
        have hyy' : y ≠ y' := fun h ↦ by
          have := congrArg Subtype.val (congrArg PBWMode.deg h); omega
        have hy1 : 1 ≤ α y := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy)
        simp [α₁, γ, Finsupp.add_apply, hypL, hypN, hyy']; omega
    exact Or.inr (Or.inr ⟨hlth₁.trans hlth₂.symm, hdeg_eq_seq,
      listLexGt_map_mode_of_map_deg_eq hdeg_eq_seq hlex_dual⟩)

private noncomputable def shiftNegOnePosAct (φ : WhittakerFunction gNegOne) (k : ℤ)
    (posPart zeroPart : MMode →₀ ℕ) : UniversalWhittakerModule gNegOne φ :=
  let wPos := posPart.toMultiset.sort (· ≤ ·)
  ∑ j : Fin wPos.length, gMon (wPos.take j) •
    (UniversalEnvelopingAlgebra.ι ℂ ⁅D (-1) (by omega) k, (gGeZeroBasis (wPos.get j) : LoopWitt)⁆ •
      (gMon (wPos.drop (j + 1)) • gPBW φ zeroPart))

private lemma gNegOneShiftedOp_smul_pos_zero_split (φ : WhittakerFunction gNegOne) (k : ℤ)
    {posPart zeroPart : MMode →₀ ℕ}
    (hpos : ∀ p ∈ posPart.support, 0 < p.deg.1) (hzero : ∀ q ∈ zeroPart.support, q.deg.1 = 0) :
    gNegOneShiftedOp φ k • gPBW φ (posPart + zeroPart) =
      shiftNegOnePosAct φ k posPart zeroPart +
        gMon (posPart.toMultiset.sort (· ≤ ·)) • (gNegOneShiftedOp φ k • gPBW φ zeroPart) := by
  conv_lhs =>
    rw [gNegOnePBWBasis_split_pos_zero φ hpos hzero, gNegOneShiftedOp_def, sub_smul,
      algebraMap_smul, gNegOneModeFun_T, comm_ι_pbwMonomial_smul]
  dsimp only [shiftNegOnePosAct]
  rw [gNegOneShiftedOp_def, sub_smul, algebraMap_smul, smul_sub,
    smul_comm (gMon _) (gNegOneModeFun φ (LaurentPolynomial.T k)), gNegOneModeFun_T]
  abel

private lemma not_mem_support_pos_smul_shifted_zero (φ : WhittakerFunction gNegOne) (k : ℤ)
    {posPart zeroPart α' : MMode →₀ ℕ}
    (hpos : ∀ p ∈ posPart.support, 0 < p.deg.1) (hzero : ∀ q ∈ zeroPart.support, q.deg.1 = 0)
    (hlth : lth (posPart + zeroPart) ≤ lth α') :
    (gRep φ (gMon (posPart.toMultiset.sort (· ≤ ·)) •
      (gNegOneShiftedOp φ k • gPBW φ zeroPart))) α' = 0 := by
  by_contra hne0
  have hmem := Finsupp.mem_support_iff.mpr hne0
  rw [expand_in_gNegOnePBWBasis φ (gNegOneShiftedOp φ k • gPBW φ zeroPart),
    Finset.smul_sum, map_sum (gRep φ)] at hmem
  obtain ⟨δ, hδ, hδ'⟩ := mem_support_finset_sum_gNegOne hmem
  rw [smul_comm (gMon _), map_smul (gRep φ)] at hδ'
  have hδ'' := Finsupp.support_smul hδ'
  obtain ⟨hδ0, hδ_lth, _⟩ :=
    (gNegOneShiftedOp_smul_gNegOnePBWBasis_deg_zero_expand φ k zeroPart hzero).2 δ hδ
  rw [← gNegOnePBWBasis_split_pos_zero φ hpos hδ0, (gPBW φ).repr_self] at hδ''
  have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hδ'')
  rw [heq, lth_add, lth_add] at hlth; omega

private lemma shiftNegOnePosAct_term_eq (φ : WhittakerFunction gNegOne) (m : ℤ)
    (wPos : List MMode) (hwPos : ∀ p ∈ wPos, 0 < p.deg.1)
    (zeroPart : MMode →₀ ℕ) (j : Fin wPos.length) :
    gMon (wPos.take j) •
      (UniversalEnvelopingAlgebra.ι ℂ
          ⁅D (-1) (by omega) m, (gGeZeroBasis (wPos.get j) : LoopWitt)⁆ •
        (gMon (wPos.drop (j + 1)) • gPBW φ zeroPart)) =
      (((wPos.get j).deg.1 + 1 : ℤ) : ℂ) •
        (gMon ((wPos.take j ++
          (⟨⟨(wPos.get j).deg.1 - 1, by have := hwPos _ (List.get_mem wPos j); omega⟩,
            m + (wPos.get j).mode⟩ : MMode) :: wPos.drop (j + 1)) ++
          zeroPart.toMultiset.sort (· ≤ ·)) • vGen φ) := by
  let y := wPos.get j; have hy_pos := hwPos y (List.get_mem wPos j)
  let y' : MMode := ⟨⟨y.deg.1 - 1, by omega⟩, m + y.mode⟩
  have hy'_eq : y' = ⟨⟨(wPos.get j).deg.1 - 1,
      by have := hwPos _ (List.get_mem wPos j); omega⟩, m + (wPos.get j).mode⟩ := rfl
  have hbr : ⁅D (-1) (by omega) m, (gGeZeroBasis y : LoopWitt)⁆ =
      ((y.deg.1 + 1 : ℤ) : ℂ) • (gGeZeroBasis y' : LoopWitt) := by
    rw [coe_gGeZeroBasis, coe_gGeZeroBasis, lie_D]
    have hge : -1 ≤ -1 + y.deg.1 := by omega
    simp only [hge, ↓reduceDIte, Int.cast_smul_eq_zsmul]; congr 2
    dsimp [y']; omega
  rw [hbr, map_smul, smul_assoc, smul_comm (gMon (wPos.take j)), gNegOnePBWBasis_apply,
    ← mul_smul (gMon (wPos.drop (j + 1))), ← gMon_append,
    ← mul_smul (UniversalEnvelopingAlgebra.ι ℂ (gGeZeroBasis y' : LoopWitt)),
    ← gMon_cons, ← mul_smul, ← gMon_append, ← hy'_eq]
  congr 2; simp [List.cons_append, List.append_assoc]

private lemma shiftNegOnePosAct_props (φ : WhittakerFunction gNegOne)
    (posPart zeroPart : MMode →₀ ℕ)
    (hpos_ne : posPart ≠ 0) (hpos : ∀ p ∈ posPart.support, 0 < p.deg.1)
    (hzero : ∀ q ∈ zeroPart.support, q.deg.1 = 0) :
    let α := posPart + zeroPart
    let pLastPos := posPart.support.max' (Finsupp.support_nonempty_iff.mpr hpos_ne)
    ∀ (m : ℤ),
      let pNewPos : MMode :=
        ⟨⟨pLastPos.deg.1 - 1, by have := hpos pLastPos (Finset.max'_mem _ _); omega⟩,
          m + pLastPos.mode⟩
      let α₁ := α - Finsupp.single pLastPos 1 + Finsupp.single pNewPos 1
      shiftNegOnePosAct φ m posPart zeroPart ≠ 0 ∧
        (gRep φ (shiftNegOnePosAct φ m posPart zeroPart)) α₁ =
          ((pLastPos.deg.1 + 1 : ℤ) : ℂ) * (α pLastPos : ℂ) ∧
        (∀ β ∈ (gRep φ (shiftNegOnePosAct φ m posPart zeroPart)).support,
          (β ≠ α₁ → pbwGt α₁ β) ∧ lthAt α ⟨0, le_rfl⟩ ≤ lthAt β ⟨0, le_rfl⟩ ∧
          (lthAt α ⟨0, le_rfl⟩ = 1 → lthAt β ⟨0, le_rfl⟩ = 1 →
            modeSetAt β ⟨0, le_rfl⟩ ⊆ modeSetAt α ⟨0, le_rfl⟩)) ∧
        (m > pbwModeAbsSumMain α + ∑ p ∈ α.support, |p.mode| →
          ∀ β ∈ (gRep φ (shiftNegOnePosAct φ m posPart zeroPart)).support,
            ¬ (modeSet β ⊆ modeSet α)) := by
  intro α pLastPos m pNewPos α₁
  have hpLast_mem : pLastPos ∈ posPart.support := Finset.max'_mem _ _
  have hpLast_pos : 0 < pLastPos.deg.1 := hpos pLastPos hpLast_mem
  have hpLast_α : pLastPos ∈ α.support := by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply]
    have := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hpLast_mem); omega
  have hα_pos_eq : α pLastPos = posPart pLastPos := by
    have hz0 : zeroPart pLastPos = 0 := by
      by_contra hne0; have := hzero pLastPos (Finsupp.mem_support_iff.mpr hne0); omega
    simp [α, hz0]
  let wPos := posPart.toMultiset.sort (· ≤ ·)
  let wZero := zeroPart.toMultiset.sort (· ≤ ·)
  have hwPos_f : Multiset.toFinsupp (wPos : Multiset MMode) = posPart := toFinsupp_sort_eq posPart
  have hwZero_f : Multiset.toFinsupp (wZero : Multiset MMode) = zeroPart :=
    toFinsupp_sort_eq zeroPart
  have hwPos_pos : ∀ p ∈ wPos, 0 < p.deg.1 := fun p hp ↦
    hpos p ((Finsupp.mem_toMultiset _ _).1 ((Multiset.mem_sort (· ≤ ·)).mp hp))
  have hwZero_0 : ∀ q ∈ wZero, q.deg.1 = 0 := fun q hq ↦
    hzero q ((Finsupp.mem_toMultiset _ _).1 ((Multiset.mem_sort (· ≤ ·)).mp hq))
  have hwZero_pair : wZero.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hwZero_len : wZero.length = lthAt α ⟨0, le_rfl⟩ := by
    rw [← lthAt_zero_toFinsupp_of_deg_zero wZero hwZero_0, hwZero_f]
    dsimp only [α]; rw [lthAt_add, lthAt_zero_eq_zero_of_pos hpos, zero_add]
  have hα₁_eq :
      α₁ = (posPart - Finsupp.single pLastPos 1 + Finsupp.single pNewPos 1) + zeroPart := by
    dsimp only [α₁, α]; rw [add_comm posPart zeroPart,
      add_tsub_assoc_of_le (single_le_of_mem_support hpLast_mem), add_comm zeroPart _]
    exact add_right_comm (posPart - Finsupp.single pLastPos 1) zeroPart (Finsupp.single pNewPos 1)
  let termPos : Fin wPos.length → UniversalWhittakerModule gNegOne φ := fun j ↦
    let y := wPos.get j
    let y' : MMode :=
      ⟨⟨y.deg.1 - 1, by have := hwPos_pos y (List.get_mem wPos j); omega⟩, m + y.mode⟩
    ((y.deg.1 + 1 : ℤ) : ℂ) •
      (gMon ((wPos.take j ++ y' :: wPos.drop (j + 1)) ++ wZero) • vGen φ)
  have hu₁_eq : shiftNegOnePosAct φ m posPart zeroPart = ∑ j : Fin wPos.length, termPos j := by
    dsimp only [shiftNegOnePosAct]
    exact Finset.sum_congr rfl fun j _ ↦ shiftNegOnePosAct_term_eq φ m wPos hwPos_pos zeroPart j
  have hlast_props : ∀ j : Fin wPos.length, wPos.get j = pLastPos →
      (gRep φ (termPos j)) α₁ = ((pLastPos.deg.1 + 1 : ℤ) : ℂ) ∧
        ∀ β ∈ (gRep φ (termPos j)).support, β ≠ α₁ → pbwGt α₁ β := by
    intro j hjp
    have hjp_d : (wPos.get j).deg.1 = pLastPos.deg.1 := congrArg (fun p : MMode ↦ p.deg.1) hjp
    have hjp_m : (wPos.get j).mode = pLastPos.mode := congrArg PBWMode.mode hjp
    let y' : MMode :=
      ⟨⟨(wPos.get j).deg.1 - 1, by have := hwPos_pos _ (List.get_mem wPos j); omega⟩,
        m + (wPos.get j).mode⟩
    have hy'_eq : y' = pNewPos :=
      PBWMode.ext (Subtype.ext (by change (wPos.get j).deg.1 - 1 = pLastPos.deg.1 - 1; rw [hjp_d]))
        (by change m + (wPos.get j).mode = m + pLastPos.mode; rw [hjp_m])
    have hlth_α₁ : lth α₁ = (wPos ++ wZero).length := by
      rw [List.length_append, ← lth_toFinsupp_coe_gNegOne wPos, hwPos_f,
        ← lth_toFinsupp_coe_gNegOne wZero, hwZero_f, ← lth_add]
      exact lth_single_sub_add hpLast_α
    have hcomm_rep : ∀ (r : ℕ) (pref : List MMode),
        (pref ++ List.replicate r pLastPos).Pairwise (· ≤ ·) →
        (∀ a ∈ pref, a ∈ posPart.support) →
        Multiset.toFinsupp (((pref ++ List.replicate r pLastPos) ++ wZero : List MMode) :
          Multiset MMode) = α - Finsupp.single pLastPos 1 →
        (gRep φ (gMon ((pref ++ pNewPos :: List.replicate r pLastPos) ++ wZero) • vGen φ)) α₁ = 1 ∧
          ∀ β ∈ (gRep φ (gMon ((pref ++ pNewPos :: List.replicate r pLastPos) ++ wZero) •
            vGen φ)).support, β ≠ α₁ → lth β < lth α₁ := by
      intro r; induction r with
      | zero =>
        intro pref hpref_p hpref_pos hpref_f
        have hpref_y' : (pref ++ [pNewPos]).Pairwise (· ≤ ·) := by
          rw [List.replicate_zero, List.append_nil] at hpref_p
          refine List.pairwise_append.mpr
            ⟨hpref_p, List.pairwise_singleton _ _, fun a ha z hz ↦ ?_⟩
          rw [List.mem_singleton.mp hz]
          have ha_le : a ≤ pLastPos := Finset.le_max' posPart.support a (hpref_pos a ha)
          have hp_lt : pLastPos ≤ pNewPos :=
            Or.inl (Subtype.mk_lt_mk.mpr (by change pLastPos.deg.1 - 1 < pLastPos.deg.1; omega))
          exact le_trans ha_le hp_lt
        have hf_eq : Multiset.toFinsupp (((pref ++ [pNewPos]) ++ wZero : List MMode) :
            Multiset MMode) = α₁ := by
          rw [List.replicate_zero, List.append_nil] at hpref_f
          have hms1 : (((pref ++ [pNewPos]) ++ wZero : List MMode) : Multiset MMode) =
              {pNewPos} + ((pref ++ wZero : List MMode) : Multiset MMode) := by
            simp [Multiset.singleton_add]
          rw [hms1, map_add, Multiset.toFinsupp_singleton, hpref_f, add_comm]
        have hmon_eq : gMon ((pref ++ [pNewPos]) ++ wZero) • vGen φ = gPBW φ α₁ := by
          rw [pbwMonomial_append_eq_gNegOnePBWBasis φ hpref_y' hwZero_pair (fun a _ z hz ↦ by
            have hz0 := hwZero_0 z hz; have ha0 := a.deg.2; change z.deg.1 ≤ a.deg.1; omega),
            hf_eq]
        simp only [List.replicate_zero, hmon_eq, (gPBW φ).repr_self]
        refine ⟨Finsupp.single_eq_same, fun β hβ hne ↦ ?_⟩
        exact absurd (Finset.mem_singleton.mp (Finsupp.support_single_subset hβ)) hne
      | succ r ih =>
        intro pref hpref_p hpref_pos hpref_f
        have hlist_eq : (pref ++ pNewPos :: List.replicate (r + 1) pLastPos) ++ wZero =
            pref ++ (pNewPos :: pLastPos :: (List.replicate r pLastPos ++ wZero)) := by
          simp [List.replicate_succ]
        have hlist1_eq : ((pref ++ [pLastPos]) ++ pNewPos :: List.replicate r pLastPos) ++ wZero =
            pref ++ (pLastPos :: pNewPos :: (List.replicate r pLastPos ++ wZero)) := by
          simp
        let z_br : MMode := ⟨⟨pNewPos.deg.1 + pLastPos.deg.1,
            by have := pNewPos.deg.2; have := pLastPos.deg.2; omega⟩,
          pNewPos.mode + pLastPos.mode⟩
        let u_br := pref ++ (z_br :: (List.replicate r pLastPos ++ wZero))
        have hsplit : gMon ((pref ++ pNewPos :: List.replicate (r + 1) pLastPos) ++ wZero) =
            gMon (((pref ++ [pLastPos]) ++ pNewPos :: List.replicate r pLastPos) ++ wZero) +
              ((pLastPos.deg.1 - pNewPos.deg.1 : ℤ) : ℂ) • gMon u_br := by
          rw [hlist_eq, hlist1_eq, gMon_append, gMon_append, gMon_append]
          dsimp only [gMon]
          rw [pbwMonomial_cons_cons_swap, ← Algebra.mul_smul_comm, ← mul_add]
        have hpref'_p : ((pref ++ [pLastPos]) ++ List.replicate r pLastPos).Pairwise (· ≤ ·) := by
          simpa [List.replicate_succ] using hpref_p
        have hpref'_pos : ∀ a ∈ pref ++ [pLastPos], a ∈ posPart.support := by
          intro a ha; rcases List.mem_append.mp ha with hap | hal
          · exact hpref_pos a hap
          · rw [List.mem_singleton.mp hal]; exact hpLast_mem
        have hpref'_f : Multiset.toFinsupp
            ((((pref ++ [pLastPos]) ++ List.replicate r pLastPos) ++ wZero : List MMode) :
              Multiset MMode) = α - Finsupp.single pLastPos 1 := by
          simpa [List.replicate_succ] using hpref_f
        obtain ⟨ih1, ih2⟩ := ih (pref ++ [pLastPos]) hpref'_p hpref'_pos hpref'_f
        have hubr_len : u_br.length < lth α₁ := by
          have h1 := lth_add (α - Finsupp.single pLastPos 1) (Finsupp.single pLastPos 1)
          rw [tsub_add_cancel_of_le (single_le_of_mem_support hpLast_α), lth_single] at h1
          have h2 : lth α₁ = lth α := lth_single_sub_add hpLast_α
          have hlen1 : (((pref ++ [pLastPos]) ++ List.replicate r pLastPos) ++ wZero).length =
              lth α₁ - 1 := by
            rw [← lth_toFinsupp_coe_gNegOne, hpref'_f]; omega
          have hlen2 : u_br.length =
              (((pref ++ [pLastPos]) ++ List.replicate r pLastPos) ++ wZero).length := by
            simp [u_br]
          omega
        have hubr_lth : ∀ β ∈ (gRep φ (gMon u_br • vGen φ)).support, lth β < lth α₁ := by
          intro β hβ; by_cases hβu : β = Multiset.toFinsupp (u_br : Multiset MMode)
          · rw [hβu, lth_toFinsupp_coe_gNegOne]; exact hubr_len
          · exact lt_trans (lth_lt_length_of_mem_support_ne_gNegOne φ u_br hβ hβu) hubr_len
        rw [hsplit, add_smul, smul_assoc, map_add (gRep φ), map_smul (gRep φ)]
        refine ⟨?_, fun β hβ hne_α₁ ↦ ?_⟩
        · rw [Finsupp.add_apply, Finsupp.smul_apply, ih1, smul_eq_mul]
          have hbr0 : (gRep φ (gMon u_br • vGen φ)) α₁ = 0 :=
            Finsupp.notMem_support_iff.mp fun h ↦ Nat.ne_of_lt (hubr_lth α₁ h) rfl
          rw [hbr0, mul_zero, add_zero]
        · rcases Finset.mem_union.mp (Finsupp.support_add hβ) with h1 | h2
          · exact ih2 β h1 hne_α₁
          · exact hubr_lth β (Finsupp.support_smul h2)
    have hdrop_rep : wPos.drop (j + 1) = List.replicate (wPos.drop (j + 1)).length pLastPos := by
      refine List.eq_replicate_iff.mpr ⟨rfl, fun z hz ↦ ?_⟩
      have hw_pair : wPos.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
      have hsplit : wPos = wPos.take j ++ wPos.get j :: wPos.drop (j + 1) := by simp
      rw [hsplit] at hw_pair
      have hp_le_z : pLastPos ≤ z := by
        rw [← hjp]; exact (List.pairwise_cons.mp (List.pairwise_append.mp hw_pair).2.1).1 z hz
      have hz_le_p : z ≤ pLastPos := Finset.le_max' posPart.support z (by
        rw [← hwPos_f, Finsupp.mem_support_iff, Multiset.toFinsupp_apply]
        exact Nat.ne_of_gt
          (Multiset.count_pos.mpr (Multiset.mem_coe.mpr (List.mem_of_mem_drop hz))))
      exact le_antisymm hz_le_p hp_le_z
    have htake_rep_p : (wPos.take j ++ List.replicate (wPos.drop (j + 1)).length pLastPos).Pairwise
        (· ≤ ·) := by
      rw [← hdrop_rep]
      have hw_pair : wPos.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
      have hsplit : wPos = wPos.take j ++ wPos.get j :: wPos.drop (j + 1) := by simp
      rw [hsplit] at hw_pair; have h1 := List.pairwise_append.mp hw_pair
      exact List.pairwise_append.mpr
        ⟨h1.1, (List.pairwise_cons.mp h1.2.1).2, fun a ha z hz ↦
          h1.2.2 a ha z (List.mem_cons_of_mem _ hz)⟩
    have htake_pos : ∀ a ∈ wPos.take j, a ∈ posPart.support := fun a ha ↦ by
      rw [← hwPos_f, Finsupp.mem_support_iff, Multiset.toFinsupp_apply]
      exact Nat.ne_of_gt (Multiset.count_pos.mpr
        (Multiset.mem_coe.mpr (List.mem_of_mem_take ha)))
    have htake_rep_f : Multiset.toFinsupp (((wPos.take j ++
        List.replicate (wPos.drop (j + 1)).length pLastPos) ++ wZero : List MMode) :
        Multiset MMode) = α - Finsupp.single pLastPos 1 := by
      rw [← hdrop_rep]
      have hsplit : wPos = wPos.take j ++ wPos.get j :: wPos.drop (j + 1) := by simp
      have hms_w : (wPos : Multiset MMode) =
          {wPos.get j} + ((wPos.take j ++ wPos.drop (j + 1) : List MMode) : Multiset MMode) := by
        conv_lhs => rw [hsplit]
        have hc : ((wPos.get j :: wPos.drop (j + 1) : List MMode) : Multiset MMode) =
            {wPos.get j} + (wPos.drop (j + 1) : Multiset MMode) := rfl
        rw [← Multiset.coe_add, hc, ← Multiset.coe_add]; abel
      rw [← Multiset.coe_add, map_add, hwZero_f]
      have h1 : Multiset.toFinsupp ((wPos.take j ++ wPos.drop (j + 1) : List MMode) :
          Multiset MMode) = posPart - Finsupp.single pLastPos 1 := by
        have := congrArg (Multiset.toFinsupp · - Finsupp.single pLastPos 1) hms_w
        rw [hwPos_f, map_add, Multiset.toFinsupp_singleton, hjp, add_tsub_cancel_left] at this
        exact this.symm
      rw [h1]; dsimp only [α]; rw [add_comm posPart zeroPart,
        add_tsub_assoc_of_le (single_le_of_mem_support hpLast_mem), add_comm zeroPart _]
    obtain ⟨h1, h2⟩ := hcomm_rep (wPos.drop (j + 1)).length (wPos.take j)
      htake_rep_p htake_pos htake_rep_f
    have hcoeff_eq : (((wPos.get j).deg.1 + 1 : ℤ) : ℂ) = ((pLastPos.deg.1 + 1 : ℤ) : ℂ) := by
      rw [hjp]
    have hy'_eq' : (⟨⟨(wPos.get j).deg.1 - 1, by have := hwPos_pos _ (List.get_mem wPos j); omega⟩,
        m + (wPos.get j).mode⟩ : MMode) = pNewPos := hy'_eq
    dsimp only [termPos]; rw [hcoeff_eq, hy'_eq', hdrop_rep, map_smul (gRep φ)]
    refine ⟨?_, fun β hβ hne ↦ Or.inl (h2 β (Finsupp.support_smul hβ) hne)⟩
    rw [Finsupp.smul_apply, h1, smul_eq_mul, mul_one]
  have hlt_term : ∀ j : Fin wPos.length, wPos.get j ≠ pLastPos →
      ∀ β ∈ (gRep φ (termPos j)).support, pbwGt α₁ β := by
    intro j hjne β hβ; let y := wPos.get j
    have hy_mem : y ∈ posPart.support := by
      rw [← hwPos_f, Finsupp.mem_support_iff, Multiset.toFinsupp_apply]
      exact Nat.ne_of_gt (Multiset.count_pos.mpr (Multiset.mem_coe.mpr (List.get_mem wPos j)))
    have hy_α : y ∈ α.support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply]
      have := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy_mem); omega
    have hylt : y < pLastPos := lt_of_le_of_ne (Finset.le_max' posPart.support y hy_mem) hjne
    let y' : MMode :=
      ⟨⟨y.deg.1 - 1, by have := hwPos_pos y (List.get_mem wPos j); omega⟩, m + y.mode⟩
    let u' := (wPos.take j ++ y' :: wPos.drop (j + 1)) ++ wZero
    dsimp only [termPos] at hβ; rw [map_smul] at hβ; have hβ' := Finsupp.support_smul hβ
    let γ := Multiset.toFinsupp (u' : Multiset MMode)
    have hγ_eq : γ = α - Finsupp.single y 1 + Finsupp.single y' 1 := by
      dsimp only [γ, u']; rw [toFinsupp_take_cons_drop_append, hwPos_f, hwZero_f]
      dsimp only [α]; rw [add_comm posPart zeroPart,
        add_tsub_assoc_of_le (single_le_of_mem_support hy_mem), add_comm _ zeroPart, ← add_assoc]
    have hlth_α₁ : lth α₁ = (wPos ++ wZero).length := by
      rw [List.length_append, ← lth_toFinsupp_coe_gNegOne wPos, hwPos_f,
        ← lth_toFinsupp_coe_gNegOne wZero, hwZero_f, ← lth_add]
      exact lth_single_sub_add hpLast_α
    by_cases hβγ : β = γ
    · rw [hβγ, hγ_eq]; exact pbwGt_single_sub_add_of_lt hpLast_α hy_α hylt rfl rfl
    · have hlt_u' := lth_lt_length_of_mem_support_ne_gNegOne φ u' hβ' hβγ
      have hj_lt : (j : ℕ) < wPos.length := j.isLt
      have hu'_len : u'.length = (wPos ++ wZero).length := by
        dsimp only [u']; simp [List.length_take, List.length_drop]; omega
      exact Or.inl (by omega)
  have hcoeff_α₁ : (gRep φ (shiftNegOnePosAct φ m posPart zeroPart)) α₁ =
      ((pLastPos.deg.1 + 1 : ℤ) : ℂ) * (α pLastPos : ℂ) := by
    rw [hu₁_eq, map_sum (gRep φ), finsupp_sum_apply_eval,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin wPos.length ↦ wPos.get j = pLastPos)]
    have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin wPos.length ↦ wPos.get j = pLastPos),
        (gRep φ (termPos j)) α₁) = ((pLastPos.deg.1 + 1 : ℤ) : ℂ) * (α pLastPos : ℂ) := by
      have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin wPos.length ↦ wPos.get j = pLastPos),
          (gRep φ (termPos j)) α₁ = ((pLastPos.deg.1 + 1 : ℤ) : ℂ) := fun j hj ↦
        (hlast_props j (Finset.mem_filter.mp hj).2).1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, count_get_eq_list_count,
        ← Multiset.coe_count, Multiset.sort_eq, nsmul_eq_mul, mul_comm,
        Finsupp.count_toMultiset, hα_pos_eq]
    have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin wPos.length ↦ ¬ wPos.get j = pLastPos),
        (gRep φ (termPos j)) α₁) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_; by_contra hne0
      exact pbwGt_irrefl α₁
        (hlt_term j (Finset.mem_filter.mp hj).2 α₁ (Finsupp.mem_support_iff.mpr hne0))
    rw [h1, h2, add_zero]
  have hu₁_ne : shiftNegOnePosAct φ m posPart zeroPart ≠ 0 := by
    intro h0; rw [h0, map_zero, Finsupp.zero_apply] at hcoeff_α₁
    exact mul_ne_zero (by exact_mod_cast (by omega : pLastPos.deg.1 + 1 ≠ 0))
      (Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hpLast_α)) hcoeff_α₁.symm
  have hlth0_u₁ : ∀ β ∈ (gRep φ (shiftNegOnePosAct φ m posPart zeroPart)).support,
      lthAt α ⟨0, le_rfl⟩ ≤ lthAt β ⟨0, le_rfl⟩ ∧ (lthAt α ⟨0, le_rfl⟩ = 1 →
        lthAt β ⟨0, le_rfl⟩ = 1 → modeSetAt β ⟨0, le_rfl⟩ ⊆ modeSetAt α ⟨0, le_rfl⟩) := by
    intro β hβ; rw [hu₁_eq, map_sum (gRep φ)] at hβ
    obtain ⟨j, _, hβj⟩ := mem_support_finset_sum_gNegOne hβ
    dsimp only [termPos] at hβj; rw [map_smul] at hβj; have hβj' := Finsupp.support_smul hβj
    let y := wPos.get j; have hy_pos := hwPos_pos y (List.get_mem wPos j)
    let y' : MMode := ⟨⟨y.deg.1 - 1, by omega⟩, m + y.mode⟩
    let u_prefix := wPos.take j ++ y' :: wPos.drop (j + 1)
    have htail := mem_support_pbwMonomial_append_zero_tail φ u_prefix hwZero_pair hwZero_0 hβj'
    have hmodeSet_eq : (wZero.map PBWMode.mode).toFinset = modeSetAt α ⟨0, le_rfl⟩ := by
      ext mode_v; simp only [List.mem_toFinset, List.mem_map, modeSetAt_def, Finset.mem_image,
        Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rintro ⟨q, hq, rfl⟩
        have hq_supp : q ∈ α.support := by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply]
          have : 1 ≤ zeroPart q := by
            rw [← hwZero_f, Multiset.toFinsupp_apply]
            exact Nat.one_le_iff_ne_zero.mpr
              (Nat.ne_of_gt (Multiset.count_pos.mpr (Multiset.mem_coe.mpr hq)))
          omega
        exact ⟨q, ⟨hq_supp, Subtype.ext (hwZero_0 q hq)⟩, rfl⟩
      · rintro ⟨q, ⟨hq_supp, hq0⟩, rfl⟩; refine ⟨q, ?_, rfl⟩
        change q ∈ wZero; rw [Multiset.mem_sort, Finsupp.mem_toMultiset, Finsupp.mem_support_iff]
        rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hq_supp
        have hpos0 : posPart q = 0 := by
          by_contra hne0; have := hpos q (Finsupp.mem_support_iff.mpr hne0)
          have : q.deg.1 = 0 := congrArg Subtype.val hq0; omega
        omega
    refine ⟨by rw [← hwZero_len]; exact htail.1, fun hα1 hβ1 ↦ ?_⟩
    rw [← hmodeSet_eq]; refine htail.2 ?_ (hβ1.trans (hα1.symm.trans hwZero_len.symm))
    have htake0 : (wPos.take j).filter (fun x ↦ decide (x.deg.1 = 0)) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx ↦ by
        have := hwPos_pos x (List.mem_of_mem_take hx); simp; omega
    have hdrop0 : (wPos.drop (j + 1)).filter (fun x ↦ decide (x.deg.1 = 0)) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx ↦ by
        have := hwPos_pos x (List.mem_of_mem_drop hx); simp; omega
    simp only [u_prefix, List.filter_append, htake0, hdrop0, List.filter_cons, List.nil_append]
    split_ifs <;> simp
  refine ⟨hu₁_ne, hcoeff_α₁, fun β hβ ↦ ⟨fun hne_α₁ ↦ ?_, (hlth0_u₁ β hβ).1, (hlth0_u₁ β hβ).2⟩,
    fun hm_gt β hβ hsub ↦ ?_⟩
  · rw [hu₁_eq, map_sum (gRep φ)] at hβ
    obtain ⟨j, _, hβj⟩ := mem_support_finset_sum_gNegOne hβ
    by_cases hjp : wPos.get j = pLastPos
    · exact (hlast_props j hjp).2 β hβj hne_α₁
    · exact hlt_term j hjp β hβj
  · rw [hu₁_eq, map_sum (gRep φ)] at hβ
    obtain ⟨j, _, hβj⟩ := mem_support_finset_sum_gNegOne hβ
    dsimp only [termPos] at hβj; rw [map_smul] at hβj; have hβj' := Finsupp.support_smul hβj
    let y := wPos.get j
    have hy_mem : y ∈ α.support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply]
      have h1 : y ∈ posPart.support := by
        rw [← hwPos_f, Finsupp.mem_support_iff, Multiset.toFinsupp_apply]
        exact Nat.ne_of_gt (Multiset.count_pos.mpr (Multiset.mem_coe.mpr (List.get_mem wPos j)))
      have := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h1); omega
    let y' : MMode :=
      ⟨⟨y.deg.1 - 1, by have := hwPos_pos y (List.get_mem wPos j); omega⟩, m + y.mode⟩
    have hsplit : wPos = wPos.take j ++ y :: wPos.drop (j + 1) := by simp [y]
    have hsum_abs : ((wPos.take j).map fun p ↦ |p.mode|).sum +
          ((wPos.drop (j + 1) ++ wZero).map fun p ↦ |p.mode|).sum =
          pbwModeAbsSumMain α - |y.mode| := by
      have htot := wordModeAbsSumMain_sort posPart; have htot0 := wordModeAbsSumMain_sort zeroPart
      rw [wordModeAbsSumMain_def] at htot htot0
      have hsplit' : posPart.toMultiset.sort (· ≤ ·) =
          wPos.take j ++ y :: wPos.drop (j + 1) := hsplit
      rw [hsplit', List.map_append, List.map_cons, List.sum_append, List.sum_cons] at htot
      change (wZero.map fun p ↦ |p.mode|).sum = pbwModeAbsSumMain zeroPart at htot0
      simp only [List.map_append, List.sum_append]
      dsimp only [α]; rw [pbwModeAbsSumMain_add, ← htot, ← htot0]; ring
    have hy_le : |y.mode| ≤ ∑ p ∈ α.support, |p.mode| :=
      Finset.single_le_sum (f := fun p : MMode ↦ |p.mode|) (fun p _ ↦ abs_nonneg _) hy_mem
    obtain ⟨mode_m, hm_mem, hm_abs⟩ :=
      (word_sort_support_invariant_main φ ((wPos.take j ++ y' :: wPos.drop (j + 1)) ++ wZero)
        β hβj').2.2 m (pbwModeAbsSumMain α)
        ((hasMarkedModeMain_def _ _ _).mpr
          ⟨wPos.take j, wPos.drop (j + 1) ++ wZero, y', y.mode, by simp, rfl, by
            linarith [hsum_abs]⟩)
    obtain ⟨r, hr⟩ := mem_modeSet_iff.mp (hsub hm_mem)
    obtain ⟨r', hr'⟩ := mem_modeSet_iff.mp hm_mem
    have hm_lt : pbwModeAbsSumMain α + ∑ p ∈ α.support, |p.mode| < m := hm_gt
    have hm_le : |mode_m| ≤ ∑ p ∈ α.support, |p.mode| :=
      Finset.single_le_sum (f := fun p : MMode ↦ |p.mode|) (fun p _ ↦ abs_nonneg _) hr
    have hpbw_nonneg : 0 ≤ pbwModeAbsSumMain β := by
      simp only [pbwModeAbsSumMain_def, Finsupp.sum]
      exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    have h1 : m - mode_m ≤ |m - mode_m| := le_abs_self (m - mode_m)
    have h2 : |m - mode_m| = |mode_m - m| := abs_sub_comm m mode_m
    have h3 : |mode_m| ≤ pbwModeAbsSumMain β := by
      simp only [pbwModeAbsSumMain_def, Finsupp.sum]
      calc |mode_m| = (1 : ℤ) * |mode_m| := (one_mul _).symm
        _ ≤ (β ⟨r', mode_m⟩ : ℤ) * |mode_m| := mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hr'))
            (abs_nonneg _)
        _ ≤ ∑ q ∈ β.support, (β q : ℤ) * |q.mode| :=
            Finset.single_le_sum (f := fun q : MMode ↦ (β q : ℤ) * |q.mode|)
              (fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hr'
    have h4 : mode_m ≤ |mode_m| := le_abs_self mode_m
    have hm_abs' : |mode_m - m| + (pbwModeAbsSumMain β - |mode_m|) ≤
        pbwModeAbsSumMain α := hm_abs
    rw [← h2] at hm_abs'
    linarith

/-- **Lemma 4.3**: for $u \in B(\mathfrak{g}_{-1}, \varphi)$ with
$\mathrm{lth}(u) \ge 1$ and $r_n > 0$, $(\mathrm{D}(-1, k) - \varphi(t^k)) \cdot u \neq 0$,
its principal PBW basis term is $(r_n + 1) l_{r_n, s_n} v_1$ where $v_1$ replaces one copy of
$\mathrm{D}(r_n, k_{r_n, s_n})$ with $\mathrm{D}(r_n - 1, k + k_{r_n, s_n})$, and for
sufficiently large $k$ no term in the expansion has mode support contained in
$\mathcal{T}_{\mathrm{set}}(u)$. -/
theorem shiftNegOne_smul_pbwBasis_pos (φ : WhittakerFunction gNegOne) (k : ℤ)
    (α : PBWMode GeZeroDeg →₀ ℕ) (hne : α ≠ 0) (hpos : ∀ p ∈ α.support, 0 < p.deg.1) :
    let pLast := α.support.max' (Finsupp.support_nonempty_iff.mpr hne)
    let pNew : PBWMode GeZeroDeg :=
      ⟨⟨pLast.deg.1 - 1, by have := hpos pLast (Finset.max'_mem _ _); omega⟩, k + pLast.mode⟩
    let α₁ := α - Finsupp.single pLast 1 + Finsupp.single pNew 1
    let op := UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) k) -
      algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
        (gNegOneModeFun φ (LaurentPolynomial.T k))
    op • gNegOnePBWBasis φ α ≠ 0 ∧
      ((gNegOnePBWBasis φ).repr (op • gNegOnePBWBasis φ α)) α₁ =
        ((pLast.deg.1 + 1 : ℤ) : ℂ) * (α pLast : ℂ) ∧
      (∀ β ∈ ((gNegOnePBWBasis φ).repr (op • gNegOnePBWBasis φ α)).support,
        β ≠ α₁ → pbwGt α₁ β) ∧
      (∃ N : ℤ, ∀ k' > N,
        let op' := UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) k') -
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
            (gNegOneModeFun φ (LaurentPolynomial.T k'))
        ∀ β ∈ ((gNegOnePBWBasis φ).repr (op' • gNegOnePBWBasis φ α)).support,
          ¬ (modeSet β ⊆ modeSet α)) := by
  intro pLast pNew α₁ op
  have hact_eq : ∀ m : ℤ, (UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) m) -
        algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
          (gNegOneModeFun φ (LaurentPolynomial.T m))) • gPBW φ α = shiftNegOnePosAct φ m α 0 := by
    intro m; rw [← gNegOneShiftedOp_def]
    conv_lhs =>
      rw [gNegOnePBWBasis_apply, gNegOneShiftedOp_def, sub_smul, algebraMap_smul,
        comm_ι_pbwMonomial_smul, smul_comm (gNegOneModeFun φ (LaurentPolynomial.T m)) _,
        gNegOneModeFun_T, add_sub_right_comm]
    have h0 : gMon (α.toMultiset.sort (· ≤ ·)) •
          (UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) m) • vGen φ) -
        gMon (α.toMultiset.sort (· ≤ ·)) •
          (gNegOneModeFun φ (LaurentPolynomial.T m) • vGen φ) = 0 := by
      rw [← smul_sub]
      have hg := gNegOneShiftedOp_smul_whittakerGen φ m
      rw [gNegOneShiftedOp_def, sub_smul, algebraMap_smul] at hg; rw [hg, smul_zero]
    dsimp only [gMon, vGen] at h0; rw [gNegOneModeFun_T] at h0
    rw [h0, zero_add]; dsimp only [shiftNegOnePosAct]; simp
  have hprops := shiftNegOnePosAct_props φ α 0 hne hpos (by simp)
  simp only [add_zero] at hprops
  refine ⟨?_, ?_, ?_, ⟨pbwModeAbsSumMain α + ∑ p ∈ α.support, |p.mode|, fun k' hk' β hβ ↦ ?_⟩⟩
  · rw [hact_eq k]; exact (hprops k).1
  · rw [hact_eq k]; exact (hprops k).2.1
  · intro β hβ hne_α₁; rw [hact_eq k] at hβ; exact ((hprops k).2.2.1 β hβ).1 hne_α₁
  · change β ∈ (gRep φ _).support at hβ
    rw [hact_eq k'] at hβ; exact (hprops k').2.2.2 hk' β hβ

/-- **Lemma 4.4** (`\label{=0-case}`, generalized to arbitrary $\alpha$): for
$u \in B(\mathfrak{g}_{-1}, \varphi)$ (including the case $\mathrm{lth}_0(u) \ge 1$, i.e.
$r_n = 0$), $(\mathrm{D}(-1, k) - \varphi(t^k)) \cdot u = u_1(k) + u_2(k)$ with explicit
commutator terms $u_1(k) = [\mathrm{D}(-1, k), X_+] X_0 v_\varphi$ and
$u_2(k) = X_+ [\mathrm{D}(-1, k), X_0] v_\varphi$, where $u_2(k)$ has strictly smaller
$\mathrm{lth}_0$ and $\mathrm{lth}$ and mode support in $\mathcal{T}_{\mathrm{set}}(u)$, while
when $\mathcal{D}_{\mathrm{set}}(u) \neq \{0\}$ ($n \ge 2$), $u_1(k) \neq 0$ has leading PBW term
$(r_{n-1} + 1) l_{r_{n-1}, s_{n-1}} v_1$ strictly larger in `pbwGt` than every term of $u_2(k)$,
and for all sufficiently large $k'$ every support term of $u_1(k')$ escapes
$\mathcal{T}_{\mathrm{set}}(u)$. -/
theorem shiftNegOne_smul_pbwBasis_zero (φ : WhittakerFunction gNegOne) (k : ℤ)
    (α : PBWMode GeZeroDeg →₀ ℕ) :
    let posPart := α.filter (fun p ↦ 0 < p.deg.1)
    let zeroPart := α.filter (fun p ↦ p.deg.1 = 0)
    let X_pos := pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt))
      (posPart.toMultiset.sort (· ≤ ·))
    let X_zero := pbwMonomial ℂ LoopWitt (fun i ↦ (gGeZeroBasis i : LoopWitt))
      (zeroPart.toMultiset.sort (· ≤ ·))
    let u₁ (m : ℤ) : UniversalWhittakerModule gNegOne φ :=
      (UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) m) * X_pos -
        X_pos * UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) m)) •
        (X_zero • whittakerGen gNegOne φ)
    let u₂ (m : ℤ) : UniversalWhittakerModule gNegOne φ :=
      X_pos • ((UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) m) * X_zero -
        X_zero * UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) m)) •
        whittakerGen gNegOne φ)
    let op := UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) k) -
      algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
        (gNegOneModeFun φ (LaurentPolynomial.T k))
    op • gNegOnePBWBasis φ α = u₁ k + u₂ k ∧
      (∀ γ ∈ ((gNegOnePBWBasis φ).repr (u₂ k)).support,
        lthAt γ ⟨0, le_rfl⟩ < lthAt α ⟨0, le_rfl⟩ ∧
        lth γ + 1 ≤ lth α ∧ modeSet γ ⊆ modeSet α) ∧
      (posPart = 0 → u₁ k = 0) ∧
      (∀ (hpos_ne : posPart ≠ 0),
        let pLastPos := posPart.support.max' (Finsupp.support_nonempty_iff.mpr hpos_ne)
        let pNewPos : PBWMode GeZeroDeg :=
          ⟨⟨pLastPos.deg.1 - 1, by
              have hp1 := Finsupp.mem_support_iff.mp (Finset.max'_mem posPart.support
                (Finsupp.support_nonempty_iff.mpr hpos_ne))
              rw [Finsupp.filter_apply] at hp1
              split_ifs at hp1 with h
              · exact Int.le_sub_one_of_lt h
              · exact absurd rfl hp1⟩,
            k + pLastPos.mode⟩
        let α₁ := α - Finsupp.single pLastPos 1 + Finsupp.single pNewPos 1
        u₁ k ≠ 0 ∧ ((gNegOnePBWBasis φ).repr (u₁ k)) α₁ =
          ((pLastPos.deg.1 + 1 : ℤ) : ℂ) * (α pLastPos : ℂ) ∧
        (∀ β ∈ ((gNegOnePBWBasis φ).repr (u₁ k)).support,
          (β ≠ α₁ → pbwGt α₁ β) ∧ lthAt α ⟨0, le_rfl⟩ ≤ lthAt β ⟨0, le_rfl⟩ ∧
          (lthAt α ⟨0, le_rfl⟩ = 1 → lthAt β ⟨0, le_rfl⟩ = 1 →
            modeSetAt β ⟨0, le_rfl⟩ ⊆ modeSetAt α ⟨0, le_rfl⟩)) ∧
        (∀ γ ∈ ((gNegOnePBWBasis φ).repr (u₂ k)).support, pbwGt α₁ γ) ∧
        (∃ N_u : ℤ, ∀ k' > N_u, ∀ β ∈ ((gNegOnePBWBasis φ).repr (u₁ k')).support,
          ¬ (modeSet β ⊆ modeSet α))) := by
  intro posPart zeroPart X_pos X_zero u₁ u₂ op
  obtain ⟨hsplit_α, hpos_spec, hzero_spec⟩ := split_pos_zero_spec α
  change posPart + zeroPart = α at hsplit_α
  have hpos_0 : lthAt posPart ⟨0, le_rfl⟩ = 0 := lthAt_zero_eq_zero_of_pos hpos_spec
  have hα_lth0 : lthAt α ⟨0, le_rfl⟩ = lthAt zeroPart ⟨0, le_rfl⟩ := by
    rw [← hsplit_α, lthAt_add, hpos_0, zero_add]
  have hα_lth : lth α = lth posPart + lth zeroPart := by rw [← hsplit_α, lth_add]
  have hα_supp : ∀ x, x ∈ (posPart + zeroPart).support → x ∈ α.support := by
    rw [hsplit_α]; exact fun _ h ↦ h
  let wZero := zeroPart.toMultiset.sort (· ≤ ·)
  have hwZero_f : Multiset.toFinsupp (wZero : Multiset MMode) = zeroPart :=
    toFinsupp_sort_eq zeroPart
  have hwZero_0 : ∀ q ∈ wZero, q.deg.1 = 0 := fun q hq ↦
    hzero_spec q ((Finsupp.mem_toMultiset _ _).1 ((Multiset.mem_sort (· ≤ ·)).mp hq))
  have hu₁_eq : ∀ m : ℤ, u₁ m = shiftNegOnePosAct φ m posPart zeroPart := fun m ↦ by
    dsimp only [u₁, X_pos, X_zero, shiftNegOnePosAct]
    rw [sub_smul, mul_smul, mul_smul, comm_ι_pbwMonomial_smul, ← gNegOnePBWBasis_apply,
      add_sub_cancel_left]
  have hu₂_eq : ∀ m : ℤ, u₂ m = gMon (posPart.toMultiset.sort (· ≤ ·)) •
      (gNegOneShiftedOp φ m • gPBW φ zeroPart) := fun m ↦ by
    dsimp only [u₂, X_pos, X_zero]; congr 1
    rw [sub_smul, mul_smul, mul_smul, ← gNegOnePBWBasis_apply, gNegOneShiftedOp_def, sub_smul,
      algebraMap_smul, gNegOneModeFun_T]
    congr 1
    have hgen : UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) m) • vGen φ =
        φ.apply ⟨D (-1) (by omega) m, D_negOne_mem_gNegOne m⟩ • vGen φ := by
      have hg := gNegOneShiftedOp_smul_whittakerGen φ m
      rw [gNegOneShiftedOp_def, sub_smul, algebraMap_smul, gNegOneModeFun_T] at hg
      exact sub_eq_zero.mp hg
    rw [hgen, smul_comm, ← gNegOnePBWBasis_apply]
  have hact_eq : op • gPBW φ α = u₁ k + u₂ k := by
    dsimp only [op]; rw [← gNegOneShiftedOp_def, ← hsplit_α, hu₁_eq k, hu₂_eq k]
    exact gNegOneShiftedOp_smul_pos_zero_split φ k hpos_spec hzero_spec
  have hu₂_props : ∀ γ ∈ (gRep φ (u₂ k)).support,
      lthAt γ ⟨0, le_rfl⟩ < lthAt α ⟨0, le_rfl⟩ ∧ lth γ + 1 ≤ lth α ∧ modeSet γ ⊆ modeSet α := by
    intro γ hγ
    have hz_exp := (gNegOneShiftedOp_smul_gNegOnePBWBasis_deg_zero_expand φ k zeroPart hzero_spec).2
    rw [hu₂_eq k, expand_in_gNegOnePBWBasis φ (gNegOneShiftedOp φ k • gPBW φ zeroPart),
      Finset.smul_sum, map_sum (gRep φ)] at hγ
    obtain ⟨δ, hδ, hγδ⟩ := mem_support_finset_sum_gNegOne hγ
    rw [smul_comm (gMon _), map_smul (gRep φ)] at hγδ
    have hγδ' := Finsupp.support_smul hγδ; obtain ⟨hδ0, hδ_lth, hδ_mode⟩ := hz_exp δ hδ
    rw [← gNegOnePBWBasis_split_pos_zero φ hpos_spec hδ0, (gPBW φ).repr_self] at hγδ'
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hγδ')]
    refine ⟨?_, ?_, fun m hm ↦ ?_⟩
    · rw [lthAt_add, hpos_0, zero_add, hα_lth0]
      let wδ := δ.toMultiset.sort (· ≤ ·)
      have hwδ_f : Multiset.toFinsupp (wδ : Multiset MMode) = δ := toFinsupp_sort_eq δ
      have hδ_le : lthAt δ ⟨0, le_rfl⟩ ≤ lth δ := by
        rw [← hwδ_f, lthAt_zero_toFinsupp_of_deg_zero wδ (fun q hq ↦
              hδ0 q ((Finsupp.mem_toMultiset _ _).1 ((Multiset.mem_sort _).mp hq))),
            lth_toFinsupp_coe_gNegOne wδ]
      have hzero_lth_eq : lth zeroPart = lthAt zeroPart ⟨0, le_rfl⟩ := by
        rw [← hwZero_f, lthAt_zero_toFinsupp_of_deg_zero wZero hwZero_0,
          lth_toFinsupp_coe_gNegOne wZero]
      omega
    · calc lth (posPart + δ) + 1 = lth posPart + (lth δ + 1) := by rw [lth_add]; omega
        _ ≤ lth posPart + lth zeroPart := Nat.add_le_add_left hδ_lth _
        _ = lth α := hα_lth.symm
    · obtain ⟨r, hr⟩ := mem_modeSet_iff.mp hm
      dsimp only [posPart, zeroPart] at hr hα_supp hδ_mode ⊢
      rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hr
      by_cases hr1 : (α.filter (fun p ↦ 0 < p.deg.1)) ⟨r, m⟩ ≠ 0
      · exact mem_modeSet_iff.mpr
          ⟨r, hα_supp _ (Finsupp.mem_support_iff.mpr (by simp only [Finsupp.add_apply]; omega))⟩
      · simp only [ne_eq, Decidable.not_not] at hr1
        have hδ_r : δ ⟨r, m⟩ ≠ 0 := by omega
        obtain ⟨r', hr'⟩ := mem_modeSet_iff.mp
          (hδ_mode (mem_modeSet_iff.mpr ⟨r, Finsupp.mem_support_iff.mpr hδ_r⟩))
        have hz_r' : (α.filter (fun p ↦ p.deg.1 = 0)) ⟨r', m⟩ ≠ 0 := Finsupp.mem_support_iff.mp hr'
        exact mem_modeSet_iff.mpr
          ⟨r', hα_supp _ (Finsupp.mem_support_iff.mpr (by simp only [Finsupp.add_apply]; omega))⟩
  refine ⟨hact_eq, hu₂_props, ?_, ?_⟩
  · intro hpos0; rw [hu₁_eq k]; dsimp only [shiftNegOnePosAct]; simp [hpos0]
  · intro hpos_ne pLastPos pNewPos α₁
    have hprops := shiftNegOnePosAct_props φ posPart zeroPart hpos_ne hpos_spec hzero_spec
    simp only [hsplit_α] at hprops
    refine ⟨?_, ?_, ?_, fun γ hγ ↦ ?_,
        ⟨pbwModeAbsSumMain α + ∑ p ∈ α.support, |p.mode|, fun k' hk' β hβ ↦ ?_⟩⟩
    · rw [hu₁_eq k]; exact (hprops k).1
    · rw [hu₁_eq k]; exact (hprops k).2.1
    · intro β hβ; rw [hu₁_eq k] at hβ; exact (hprops k).2.2.1 β hβ
    · obtain ⟨_, hγ_lth, _⟩ := hu₂_props γ hγ
      have hp_le : Finsupp.single pLastPos 1 ≤ α := by
        rw [← hsplit_α]; exact le_add_of_le_left (single_le_of_mem_support (Finset.max'_mem _ _))
      have hlth_α₁ : lth α₁ = lth α := by
        dsimp only [α₁]; rw [lth_add, lth_single]
        conv_rhs => rw [← tsub_add_cancel_of_le hp_le, lth_add, lth_single]
      exact Or.inl (by omega)
    · rw [hu₁_eq k'] at hβ; exact (hprops k').2.2.2 hk' β hβ

/-! ### 4. Simplicity Criterion and Annihilator Whittaker Vectors (Section 4.2) -/

/-- **Proposition 4.5**: every PBW basis vector in the support of a
Whittaker vector $u \in W(\mathfrak{g}_{-1}, \varphi)_\varphi$ is either $v_\varphi$ (index $0$)
or has $\mathcal{D}_{\mathrm{set}}(v) = \{0\}$. -/
theorem eq_zero_or_degSet_eq_singleton_zero_of_mem_whittakerSpace
    (φ : WhittakerFunction gNegOne) {u : UniversalWhittakerModule gNegOne φ}
    (hu : u ∈ whittakerSpace gNegOne φ (UniversalWhittakerModule gNegOne φ))
    {α : PBWMode GeZeroDeg →₀ ℕ} (hα : α ∈ ((gNegOnePBWBasis φ).repr u).support) :
    α = 0 ∨ degSet α = {⟨0, le_rfl⟩} := by
  classical
  have hdeg0_imp : ∀ β : MMode →₀ ℕ,
      (∀ q ∈ β.support, q.deg.1 = 0) → β = 0 ∨ degSet β = {⟨0, le_rfl⟩} := by
    intro β h0; by_cases hβ0 : β = 0
    · exact Or.inl hβ0
    · refine Or.inr ?_; obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.mpr hβ0
      ext r; simp only [mem_degSet_iff, Finset.mem_singleton]
      refine ⟨fun ⟨m, hm⟩ ↦ Subtype.ext (h0 ⟨r, m⟩ hm), ?_⟩
      rintro rfl; refine ⟨q.mode, ?_⟩
      have hq_eq : (⟨⟨0, le_rfl⟩, q.mode⟩ : MMode) = q :=
        PBWMode.ext (Subtype.ext (h0 q hq)).symm rfl
      rwa [hq_eq]
  by_contra hnot
  let S := (gRep φ u).support
  let S_pos := S.filter (fun β ↦ β ≠ 0 ∧ ¬ ∀ q ∈ β.support, q.deg.1 = 0)
  have hα_pos : α ∈ S_pos :=
    Finset.mem_filter.mpr ⟨hα, ⟨fun h0 ↦ hnot (Or.inl h0), fun h0 ↦ hnot (hdeg0_imp α h0)⟩⟩
  obtain ⟨v₁, hv₁_pos, hv₁_max⟩ := exists_pbwGt_max_of_nonempty ⟨α, hα_pos⟩
  obtain ⟨hv₁_supp, hv₁_ne, hv₁_not0⟩ := Finset.mem_filter.mp hv₁_pos
  let posPart := v₁.filter (fun p ↦ 0 < p.deg.1)
  let zeroPart := v₁.filter (fun p ↦ p.deg.1 = 0)
  obtain ⟨hsplit_v₁, hpos_spec, hzero_spec⟩ := split_pos_zero_spec v₁
  change posPart + zeroPart = v₁ at hsplit_v₁
  have hpos_ne : posPart ≠ 0 := by
    intro h0; apply hv₁_not0; intro q hq; have := q.deg.2; by_contra hq0
    have hq_in : q ∈ posPart.support := by
      rw [Finsupp.mem_support_iff]; dsimp only [posPart]
      rw [Finsupp.filter_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      exact Finsupp.mem_support_iff.mp hq
    rw [h0] at hq_in; simp at hq_in
  let pLastPos := posPart.support.max' (Finsupp.support_nonempty_iff.mpr hpos_ne)
  have hpLast_mem : pLastPos ∈ posPart.support := Finset.max'_mem _ _
  have hpLast_dpos : 0 < pLastPos.deg.1 := hpos_spec pLastPos hpLast_mem
  have hpLast_v₁ : pLastPos ∈ v₁.support := by
    rw [← hsplit_v₁, Finsupp.mem_support_iff, Finsupp.add_apply]
    have := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hpLast_mem); omega
  let k : ℤ := (∑ β ∈ S, ∑ p ∈ β.support, |p.mode|) + |pLastPos.mode| + 1
  let pNewPos : MMode := ⟨⟨pLastPos.deg.1 - 1, by omega⟩, k + pLastPos.mode⟩
  let v₁' := v₁ - Finsupp.single pLastPos 1 + Finsupp.single pNewPos 1
  let M₀ : ℤ := k + pLastPos.mode
  have hM₀_not_mem : ∀ β ∈ S, ∀ p ∈ β.support, p.mode ≠ M₀ := by
    intro β hβ p hp hpm
    have h1 := Finset.single_le_sum (f := fun q : MMode ↦ |q.mode|) (fun _ _ ↦ abs_nonneg _) hp
    have h2 := Finset.single_le_sum (f := fun γ : MMode →₀ ℕ ↦ ∑ q ∈ γ.support, |q.mode|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hβ
    have := le_abs_self p.mode; have := neg_abs_le pLastPos.mode
    dsimp only [M₀, k] at hpm; linarith
  have hv₁'_M₀ : v₁' pNewPos = 1 := by
    have hne : pNewPos ≠ pLastPos := fun h ↦
      hM₀_not_mem v₁ hv₁_supp pLastPos hpLast_v₁ (congrArg PBWMode.mode h).symm
    have hv₁0 : v₁ pNewPos = 0 :=
      Finsupp.notMem_support_iff.mp fun h ↦ hM₀_not_mem v₁ hv₁_supp pNewPos h rfl
    simp [v₁', Finsupp.add_apply, hne, hv₁0]
  have hp_le : Finsupp.single pLastPos 1 ≤ v₁ := single_le_of_mem_support hpLast_v₁
  have hlth_v₁' : lth v₁' = lth v₁ := lth_single_sub_add hpLast_v₁
  have hact_v₁ : (gRep φ (gNegOneShiftedOp φ k • gPBW φ v₁)) v₁' =
      ((pLastPos.deg.1 + 1 : ℤ) : ℂ) * (v₁ pLastPos : ℂ) := by
    have hp21 := (shiftNegOnePosAct_props φ posPart zeroPart hpos_ne hpos_spec hzero_spec k).2.1
    simp only [hsplit_v₁] at hp21
    rw [← hsplit_v₁, gNegOneShiftedOp_smul_pos_zero_split φ k hpos_spec hzero_spec,
      LinearEquiv.map_add,
      Finsupp.add_apply (gRep φ (shiftNegOnePosAct φ k posPart zeroPart)) _ v₁',
      hsplit_v₁, hp21,
      not_mem_support_pos_smul_shifted_zero φ k hpos_spec hzero_spec (by rw [hsplit_v₁, hlth_v₁']),
      add_zero]
  have hother_zero : ∀ β ∈ S, β ≠ v₁ →
      (gRep φ (gNegOneShiftedOp φ k • gPBW φ β)) v₁' = 0 := by
    intro β hβ hβ_ne
    by_cases hβ0 : β = 0
    · subst hβ0; rw [gNegOnePBWBasis_zero, gNegOneShiftedOp_smul_whittakerGen, map_zero,
        Finsupp.zero_apply]
    · by_cases hβ_all0 : ∀ q ∈ β.support, q.deg.1 = 0
      · by_contra hne0
        have hsub := ((gNegOneShiftedOp_smul_gNegOnePBWBasis_deg_zero_expand φ k β hβ_all0).2
          v₁' (Finsupp.mem_support_iff.mpr hne0)).2.2
        obtain ⟨r, hr⟩ := mem_modeSet_iff.mp (hsub (mem_modeSet_iff.mpr ⟨pNewPos.deg,
          Finsupp.mem_support_iff.mpr (by rw [hv₁'_M₀]; exact one_ne_zero)⟩))
        exact hM₀_not_mem β hβ ⟨r, M₀⟩ hr rfl
      · have hgt := hv₁_max β (Finset.mem_filter.mpr ⟨hβ, hβ0, hβ_all0⟩) hβ_ne
        have hlth_le : lth β ≤ lth v₁ := by
          rcases hgt with hlt | ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega
        by_contra hne0; have hv₁'_mem := Finsupp.mem_support_iff.mpr hne0
        let posβ := β.filter (fun p ↦ 0 < p.deg.1)
        let zeroβ := β.filter (fun p ↦ p.deg.1 = 0)
        obtain ⟨hsplit_β, hposβ_spec, hzeroβ_spec⟩ := split_pos_zero_spec β
        change posβ + zeroβ = β at hsplit_β
        rw [← hsplit_β, gNegOneShiftedOp_smul_pos_zero_split φ k hposβ_spec hzeroβ_spec,
          map_add] at hv₁'_mem
        rcases Finset.mem_union.mp (Finsupp.support_add hv₁'_mem) with h1 | h2
        · let wPosβ := posβ.toMultiset.sort (· ≤ ·)
          let wZeroβ := zeroβ.toMultiset.sort (· ≤ ·)
          have hwPosβ_f := toFinsupp_sort_eq posβ
          have hwZeroβ_f := toFinsupp_sort_eq zeroβ
          have hwPosβ_pos : ∀ p ∈ wPosβ, 0 < p.deg.1 := fun p hp ↦
            hposβ_spec p ((Finsupp.mem_toMultiset _ _).1 ((Multiset.mem_sort _).mp hp))
          dsimp only [shiftNegOnePosAct] at h1
          rw [map_sum (gRep φ)] at h1
          obtain ⟨j, _, hj⟩ := mem_support_finset_sum_gNegOne h1
          let y := wPosβ.get j
          have hy_pos : 0 < y.deg.1 := hwPosβ_pos y (List.get_mem wPosβ j)
          let y' : MMode := ⟨⟨y.deg.1 - 1, by omega⟩, k + y.mode⟩
          let u' := (wPosβ.take j ++ y' :: wPosβ.drop (j + 1)) ++ wZeroβ
          rw [shiftNegOnePosAct_term_eq φ k wPosβ hwPosβ_pos zeroβ j, map_smul (gRep φ)] at hj
          have hj' := Finsupp.support_smul hj
          let γ := Multiset.toFinsupp (u' : Multiset MMode)
          have hv₁'_γ : v₁' = γ := by
            by_contra hne_γ
            have hlt_u' := lth_lt_length_of_mem_support_ne_gNegOne φ u' hj' hne_γ
            have hj_lt : (j : ℕ) < wPosβ.length := j.isLt
            have hu'_len : u'.length = lth β := by
              have : lth β = (wPosβ ++ wZeroβ).length := by
                rw [List.length_append, ← lth_toFinsupp_coe_gNegOne wPosβ, hwPosβ_f,
                  ← lth_toFinsupp_coe_gNegOne wZeroβ, hwZeroβ_f, ← lth_add, hsplit_β]
              dsimp only [u']; simp [List.length_take, List.length_drop] at this ⊢; omega
            omega
          have hy_mem : y ∈ posβ.support := by
            rw [← hwPosβ_f, Finsupp.mem_support_iff, Multiset.toFinsupp_apply]
            exact Nat.ne_of_gt
              (Multiset.count_pos.mpr (Multiset.mem_coe.mpr (List.get_mem wPosβ j)))
          have hγ_eq : γ = β - Finsupp.single y 1 + Finsupp.single y' 1 := by
            dsimp only [γ, u']; rw [toFinsupp_take_cons_drop_append, hwPosβ_f, hwZeroβ_f,
              add_comm _ zeroβ, ← add_assoc,
              ← add_tsub_assoc_of_le (single_le_of_mem_support hy_mem),
              add_comm zeroβ posβ, hsplit_β]
          have hγ_pNew : γ pNewPos = 1 := by rw [← hv₁'_γ, hv₁'_M₀]
          have hβ_pNew : β pNewPos = 0 :=
            Finsupp.notMem_support_iff.mp fun h ↦ hM₀_not_mem β hβ pNewPos h rfl
          have hy'_eq : y' = pNewPos := by
            by_contra hne_p
            rw [hγ_eq, Finsupp.add_apply, Finsupp.tsub_apply,
              Finsupp.single_eq_of_ne (Ne.symm hne_p), hβ_pNew] at hγ_pNew; simp at hγ_pNew
          have hy_eq : y = pLastPos := by
            have hd := congrArg (fun p : MMode ↦ p.deg.1) hy'_eq
            have hm := congrArg PBWMode.mode hy'_eq
            dsimp [y', pNewPos] at hd hm
            exact PBWMode.ext (Subtype.ext (by omega)) (by omega)
          have hy_β : pLastPos ∈ β.support := by
            rw [← hy_eq, ← hsplit_β, Finsupp.mem_support_iff, Finsupp.add_apply]
            have := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy_mem)
            dsimp only [y] at this ⊢; omega
          have hv₁_eq_β : v₁ = β := by
            have h1 := congrArg (· - Finsupp.single pNewPos 1) hv₁'_γ
            dsimp only [v₁'] at h1
            rw [hγ_eq, hy_eq, hy'_eq, add_tsub_cancel_right, add_tsub_cancel_right] at h1
            rw [← tsub_add_cancel_of_le hp_le, h1,
              tsub_add_cancel_of_le (single_le_of_mem_support hy_β)]
          exact hβ_ne hv₁_eq_β.symm
        · rw [Finsupp.mem_support_iff,
            not_mem_support_pos_smul_shifted_zero φ k hposβ_spec hzeroβ_spec
              (by rw [hsplit_β]; omega)] at h2
          exact h2 rfl
  have hcoeff_u : (gRep φ (gNegOneShiftedOp φ k • u)) v₁' = 0 := by
    rw [(mem_whittakerSpace_gNegOne_iff φ u).mp hu k, map_zero, Finsupp.zero_apply]
  conv_lhs at hcoeff_u =>
    rw [expand_in_gNegOnePBWBasis φ u, Finset.smul_sum, map_sum, finsupp_sum_apply_eval]
  rw [← Finset.add_sum_erase S _ hv₁_supp] at hcoeff_u
  have herase_zero : ∑ β ∈ S.erase v₁,
      (gRep φ (gNegOneShiftedOp φ k • (gRep φ u β • gPBW φ β))) v₁' = 0 := by
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    obtain ⟨hne, hβS⟩ := Finset.mem_erase.mp hβ
    rw [smul_comm (gNegOneShiftedOp φ k), map_smul, Finsupp.smul_apply, hother_zero β hβS hne,
      smul_eq_mul, mul_zero]
  rw [herase_zero, add_zero, smul_comm (gNegOneShiftedOp φ k), map_smul, Finsupp.smul_apply,
    hact_v₁, smul_eq_mul] at hcoeff_u
  have hd_ne : ((pLastPos.deg.1 + 1 : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : pLastPos.deg.1 + 1 ≠ 0)
  exact absurd hcoeff_u (mul_ne_zero (Finsupp.mem_support_iff.mp hv₁_supp)
    (mul_ne_zero hd_ne (Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hpLast_v₁))))

private lemma laurent_coeff_smul_T (c : ℂ) (n m : ℤ) :
    (c • LaurentPolynomial.T n : ℂ[T;T⁻¹]).coeff m = if n = m then c else 0 := by
  change c * (LaurentPolynomial.T n).coeff m = _
  rw [LaurentPolynomial.T_apply]; split_ifs <;> simp

/-- **Proposition 4.6**: if $\varphi \notin \mathcal{E}$, then
$W(\mathfrak{g}_{-1}, \varphi)_\varphi \subseteq \mathbb{C} v_\varphi$. -/
theorem whittakerSpace_le_span_of_not_mem_expPolySubmodule
    (φ : WhittakerFunction gNegOne) (hφ : gNegOneModeFun φ ∉ expPolySubmodule) :
    whittakerSpace gNegOne φ (UniversalWhittakerModule gNegOne φ) ≤
      Submodule.span ℂ {whittakerGen gNegOne φ} := by
  classical
  intro u hu
  let S := (gRep φ u).support
  by_cases hS_ne : (S.erase 0).Nonempty
  · exfalso; apply hφ; rw [← laurentAnn_ne_bot_iff_mem_expPolySubmodule]
    have hdeg0 : ∀ β ∈ S.erase 0, ∀ q ∈ β.support, q.deg.1 = 0 := by
      intro β hβ q hq; obtain ⟨hne0, hβS⟩ := Finset.mem_erase.mp hβ
      rcases eq_zero_or_degSet_eq_singleton_zero_of_mem_whittakerSpace φ hu hβS with rfl | hset
      · exact absurd rfl hne0
      · have hq_deg : q.deg ∈ degSet β := mem_degSet_iff.mpr ⟨q.mode, hq⟩
        rw [hset, Finset.mem_singleton] at hq_deg; exact congrArg Subtype.val hq_deg
    obtain ⟨v₁, hv₁_er, hv₁_max⟩ := exists_pbwGt_max_of_nonempty hS_ne
    obtain ⟨hv₁_ne0, hv₁_S⟩ := Finset.mem_erase.mp hv₁_er
    let pLast := v₁.support.max' (Finsupp.support_nonempty_iff.mpr hv₁_ne0)
    have hpLast_mem : pLast ∈ v₁.support := Finset.max'_mem _ _
    have hpLast_deg : pLast.deg = ⟨0, le_rfl⟩ := Subtype.ext (hdeg0 v₁ hv₁_er pLast hpLast_mem)
    let w₀ := v₁ - Finsupp.single pLast 1
    let f : ℂ[T;T⁻¹] := ∑ β ∈ S.erase 0,
      ∑ p ∈ β.support.filter (fun p ↦ β - Finsupp.single p 1 = w₀),
        (gRep φ u β * (β p : ℂ)) • LaurentPolynomial.T p.mode
    have hf_ann : f ∈ laurentAnn (gNegOneModeFun φ) := by
      rw [mem_laurentAnn_iff]; refine laurent_dual_ext fun k ↦ ?_
      rw [laurentAct_apply, LinearMap.zero_apply]
      have hact0 : (gRep φ (gNegOneShiftedOp φ k • u)) w₀ = 0 := by
        rw [(mem_whittakerSpace_gNegOne_iff φ u).mp hu k, map_zero, Finsupp.zero_apply]
      conv_lhs at hact0 =>
        rw [expand_in_gNegOnePBWBasis φ u, Finset.smul_sum, map_sum, finsupp_sum_apply_eval]
      rw [← Finset.sum_subset (Finset.erase_subset 0 S) fun β hβ hnot ↦ by
        have rfl_β : β = 0 := by
          by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, hβ⟩)
        subst rfl_β; rw [smul_comm (gNegOneShiftedOp φ k), gNegOnePBWBasis_zero,
          gNegOneShiftedOp_smul_whittakerGen, smul_zero, map_zero, Finsupp.zero_apply]] at hact0
      have hterm_β : ∀ β ∈ S.erase 0,
          (gRep φ (gNegOneShiftedOp φ k • (gRep φ u β • gPBW φ β))) w₀ =
          ∑ p ∈ β.support.filter (fun p ↦ β - Finsupp.single p 1 = w₀),
            gRep φ u β * ((β p : ℂ) * gNegOneModeFun φ (LaurentPolynomial.T (p.mode + k))) := by
        intro β hβ; rw [smul_comm (gNegOneShiftedOp φ k)]
        obtain ⟨err, herr_mem, hexp⟩ :=
          (gNegOneShiftedOp_smul_gNegOnePBWBasis_deg_zero_expand φ k β (hdeg0 β hβ)).1
        rw [hexp, smul_add, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        have herr_w₀ : (gRep φ err) w₀ = 0 := by
          by_contra hne0
          have hw₀_lt := mem_support_repr_of_mem_pbwSpanLt_gNegOne φ herr_mem
            (Finsupp.mem_support_iff.mpr hne0)
          have hlth_β : lth β ≤ lth v₁ := by
            by_cases hβv₁ : β = v₁
            · subst hβv₁; exact le_rfl
            · rcases hv₁_max β hβ hβv₁ with hlt | ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega
          have hlth_w₀ : lth w₀ + 1 = lth v₁ := by
            conv_rhs =>
              rw [← tsub_add_cancel_of_le (single_le_of_mem_support hpLast_mem),
                lth_add, lth_single]
          omega
        rw [map_smul, Finsupp.smul_apply, herr_w₀, smul_zero, add_zero, ← Finset.mul_sum]; congr 1
        rw [map_sum, finsupp_sum_apply_eval]
        trans (∑ p ∈ β.support, if β - Finsupp.single p 1 = w₀ then
            (β p : ℂ) * gNegOneModeFun φ (LaurentPolynomial.T (p.mode + k)) else 0)
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [map_smul, Finsupp.smul_apply, (gPBW φ).repr_self (β - Finsupp.single p 1),
            Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, add_comm k p.mode]
        · rw [← Finset.sum_filter]
      rw [Finset.sum_congr rfl hterm_β] at hact0; dsimp only [f]
      simp only [Finset.sum_mul, mul_assoc, smul_mul_assoc, map_sum, map_smul, smul_eq_mul,
        LaurentPolynomial.T_add] at hact0 ⊢
      exact hact0
    have hf_ne : f ≠ 0 := by
      intro hf0; have hcoeff := congrArg (fun g : ℂ[T;T⁻¹] ↦ g.coeff pLast.mode) hf0
      dsimp only [f] at hcoeff
      simp only [laurent_coeff_finset_sum, laurent_coeff_smul_T] at hcoeff
      change (∑ β ∈ S.erase 0, ∑ p ∈ β.support.filter (fun p ↦ β - Finsupp.single p 1 = w₀),
        if p.mode = pLast.mode then gRep φ u β * (β p : ℂ) else 0) = 0 at hcoeff
      have hinner : ∀ β ∈ S.erase 0,
          (∑ p ∈ β.support.filter (fun p ↦ β - Finsupp.single p 1 = w₀),
            if p.mode = pLast.mode then gRep φ u β * (β p : ℂ) else 0) =
          if β = v₁ then gRep φ u v₁ * (v₁ pLast : ℂ) else 0 := by
        intro β hβ; by_cases hβv₁ : β = v₁
        · rw [hβv₁, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          have hfilt :
              Finset.filter (fun p ↦ v₁ - Finsupp.single p 1 = w₀) v₁.support = {pLast} := by
            ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
            refine ⟨fun ⟨hp, hsub⟩ ↦ ?_, fun h ↦ h ▸ ⟨hpLast_mem, rfl⟩⟩
            have h1 : w₀ + Finsupp.single p 1 = w₀ + Finsupp.single pLast 1 := by
              conv_lhs => rw [← hsub, tsub_add_cancel_of_le (single_le_of_mem_support hp)]
              conv_rhs =>
                dsimp only [w₀]; rw [tsub_add_cancel_of_le (single_le_of_mem_support hpLast_mem)]
            exact Finsupp.single_left_injective one_ne_zero (add_left_cancel h1)
          rw [hfilt]; simp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβv₁]; refine Finset.sum_eq_zero fun p hp ↦ ?_
          obtain ⟨hp_supp, hsub⟩ := Finset.mem_filter.mp hp; split_ifs with hpm
          · exfalso; apply hβv₁
            have hp_eq : p = pLast := by
              apply PBWMode.ext
              · exact Subtype.ext
                  ((hdeg0 β hβ p hp_supp).trans (congrArg Subtype.val hpLast_deg).symm)
              · exact hpm
            subst hp_eq
            rw [← tsub_add_cancel_of_le (single_le_of_mem_support hp_supp), hsub]
            exact tsub_add_cancel_of_le (single_le_of_mem_support hpLast_mem)
          · rfl
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ absurd hv₁_er h] at hcoeff
      exact absurd hcoeff (mul_ne_zero (Finsupp.mem_support_iff.mp hv₁_S)
        (Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hpLast_mem)))
    rw [Submodule.ne_bot_iff]; exact ⟨f, hf_ann, hf_ne⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS_ne
    rw [expand_in_gNegOnePBWBasis φ u]
    refine Submodule.sum_mem _ fun β hβ ↦ Submodule.smul_mem _ _ ?_
    have rfl_β : β = 0 := by
      by_contra hne; have : β ∈ S.erase 0 := Finset.mem_erase.mpr ⟨hne, hβ⟩
      rw [hS_ne] at this; simp at this
    rw [rfl_β, gNegOnePBWBasis_zero]; exact Submodule.subset_span (Set.mem_singleton _)

/-- **Proposition 4.6 (Equality form)**: if $\varphi \notin \mathcal{E}$,
then $W(\mathfrak{g}_{-1}, \varphi)_\varphi = \mathbb{C} v_\varphi$. -/
theorem whittakerSpace_gNegOne_eq_span_of_not_mem_expPolySubmodule
    (φ : WhittakerFunction gNegOne) (hφ : gNegOneModeFun φ ∉ expPolySubmodule) :
    whittakerSpace gNegOne φ (UniversalWhittakerModule gNegOne φ) =
      Submodule.span ℂ {whittakerGen gNegOne φ} :=
  le_antisymm (whittakerSpace_le_span_of_not_mem_expPolySubmodule φ hφ)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (whittakerGen_mem_whittakerSpace _ _)))

/-- **Theorem 4.1**: the universal Whittaker module
$W(\mathfrak{g}_{-1}, \varphi)$ is irreducible if and only if $\varphi \notin \mathcal{E}$. -/
theorem isIrreducible_universalWhittakerModule_gNegOne_iff (φ : WhittakerFunction gNegOne) :
    LieModule.IsIrreducible ℂ LoopWitt (UniversalWhittakerModule gNegOne φ) ↔
      gNegOneModeFun φ ∉ expPolySubmodule := by
  classical
  refine ⟨fun hirr hφ ↦ isReducible_gNegOne_of_mem_expPolySubmodule φ hφ hirr, fun hφ ↦ ?_⟩
  have hgen_ne : vGen φ ≠ 0 := by
    intro h0
    have h1 : (gRep φ (gPBW φ 0)) 0 = 1 := by
      rw [(gPBW φ).repr_self, Finsupp.single_eq_same]
    dsimp only [gPBW, vGen, gRep] at h0 h1
    rw [gNegOnePBWBasis_zero, h0, LinearEquiv.map_zero] at h1
    exact zero_ne_one h1
  have hnt : Nontrivial (UniversalWhittakerModule gNegOne φ) := ⟨⟨vGen φ, 0, hgen_ne⟩⟩
  refine { eq_bot_or_eq_top := fun N ↦ ?_ }
  rw [or_iff_not_imp_left]; intro hN
  have hex : ∃ v₀ ∈ N, v₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hN (le_antisymm (fun x hx ↦ by simp [hall x hx]) bot_le)
  obtain ⟨v₀, hv₀_N, hv₀_ne⟩ := hex
  have hgen_in : ∀ (W : ℕ) (v : UniversalWhittakerModule gNegOne φ),
      v ∈ N → v ≠ 0 → ((gRep φ v).support.sup pbwWeight) ≤ W → vGen φ ∈ N := by
    intro W; induction W with
    | zero =>
      intro v hv_N hv_ne hW
      let S := (gRep φ v).support
      have hS_ne : S.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦
        hv_ne ((gRep φ).injective (by simpa using h0))
      have hS_zero : ∀ β ∈ S, β = 0 := fun β hβ ↦
        pbwWeight_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (le_trans (Finset.le_sup hβ) hW))
      have hv_eq : v = gRep φ v 0 • vGen φ := by
        conv_lhs => rw [expand_in_gNegOnePBWBasis φ v]
        have hS_eq : S = {0} := Finset.Subset.antisymm
          (fun β hβ ↦ Finset.mem_singleton.mpr (hS_zero β hβ))
          (Finset.singleton_subset_iff.mpr
            (by obtain ⟨β, hβ⟩ := hS_ne; rwa [hS_zero β hβ] at hβ))
        dsimp only [S] at hS_eq
        rw [hS_eq, Finset.sum_singleton, gNegOnePBWBasis_zero]
      have hc_ne : gRep φ v 0 ≠ 0 := fun hc0 ↦ hv_ne (by rw [hv_eq, hc0, zero_smul])
      have hsmul : ((gRep φ v 0)⁻¹ * gRep φ v 0) • vGen φ ∈ N := by
        rw [mul_smul, ← hv_eq]; exact N.smul_mem (gRep φ v 0)⁻¹ hv_N
      rw [inv_mul_cancel₀ hc_ne, one_smul] at hsmul; exact hsmul
    | succ W ih =>
      intro v hv_N hv_ne hW
      by_cases hall_zero : ∀ k : ℤ, gNegOneShiftedOp φ k • v = 0
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
          (whittakerSpace_le_span_of_not_mem_expPolySubmodule φ hφ
            ((mem_whittakerSpace_gNegOne_iff φ v).mpr hall_zero))
        have hc_ne : c ≠ 0 := fun hc0 ↦ hv_ne (by simp [hc0])
        have hsmul := N.smul_mem c⁻¹ hv_N
        rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsmul; exact hsmul
      · push Not at hall_zero; obtain ⟨k, hk_ne⟩ := hall_zero
        let v' := gNegOneShiftedOp φ k • v
        have hv'_N : v' ∈ N := by
          dsimp only [v']
          rw [gNegOneShiftedOp_def, sub_smul, algebraMap_smul, gNegOneModeFun_T,
            ← TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket]
          exact N.sub_mem (N.lie_mem hv_N) (N.smul_mem _ hv_N)
        refine ih v' hv'_N hk_ne (Finset.sup_le fun γ hγ ↦ ?_)
        dsimp only [v'] at hγ
        conv_lhs at hγ => rw [expand_in_gNegOnePBWBasis φ v, Finset.smul_sum, map_sum (gRep φ)]
        obtain ⟨β, hβ, hγβ⟩ := mem_support_finset_sum_gNegOne hγ
        rw [smul_comm (gNegOneShiftedOp φ k), map_smul (gRep φ)] at hγβ
        have hlt := pbwWeight_lt_of_mem_support_gNegOneShiftedOp φ k β γ (Finsupp.support_smul hγβ)
        have hle := le_trans (Finset.le_sup hβ) hW; omega
  have hgen_N := hgen_in _ v₀ hv₀_N hv₀_ne le_rfl
  rw [eq_top_iff, ← lieSpan_whittakerGen_eq_top gNegOne φ, LieSubmodule.lieSpan_le]
  rintro _ rfl; exact hgen_N

/-- **Theorem 4.1** (`\label{second-main-restlt}`, associative module form): the universal
Whittaker module $W(\mathfrak{g}_{-1}, \varphi)$ is simple over $U(\mathfrak{g})$ if and only
if $\varphi \notin \mathcal{E}$. -/
theorem isSimpleModule_universalWhittakerModule_gNegOne_iff (φ : WhittakerFunction gNegOne) :
    IsSimpleModule (UniversalEnvelopingAlgebra ℂ LoopWitt) (UniversalWhittakerModule gNegOne φ) ↔
      gNegOneModeFun φ ∉ expPolySubmodule :=
  (TauCeti.UniversalEnvelopingAlgebra.isIrreducible_iff_isSimpleModule
      (fun x m ↦ (TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket
        (R := ℂ) (L := LoopWitt) (M := UniversalWhittakerModule gNegOne φ) x m).symm)).symm.trans
    (isIrreducible_universalWhittakerModule_gNegOne_iff φ)

/-- **Proposition 4.7** (generalized without assuming $\varphi \in \mathcal{E}$): if
$f_1, \dots, f_s \in \mathrm{Ann}(\varphi)$, then
$\prod_{i=1}^s \mathrm{D}(0, f_i) v_\varphi \in W(\mathfrak{g}_{-1}, \varphi)_\varphi$. -/
theorem prod_DPoly_mem_whittakerSpace_gNegOne (φ : WhittakerFunction gNegOne)
    (fs : List ℂ[T;T⁻¹]) (hfs : ∀ f ∈ fs, f ∈ laurentAnn (gNegOneModeFun φ)) :
    (fs.map fun f ↦ UniversalEnvelopingAlgebra.ι ℂ (DPoly 0 (by omega) f)).prod •
      whittakerGen gNegOne φ ∈
      whittakerSpace gNegOne φ (UniversalWhittakerModule gNegOne φ) := by
  have hDPoly_sum : ∀ (s : Finset ℤ) (c : ℤ → ℂ),
      DPoly (-1) (by omega) (∑ n ∈ s, c n • LaurentPolynomial.T n) =
        ∑ n ∈ s, c n • D (-1) (by omega) n := by
    intro s c; induction s using Finset.induction_on with
    | empty => simp [DPoly_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, DPoly_add, DPoly_smul, DPoly_T, ih, Finset.sum_insert ha]
  induction fs with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_smul]
    exact whittakerGen_mem_whittakerSpace gNegOne φ
  | cons f fs ih =>
    have hf : f ∈ laurentAnn (gNegOneModeFun φ) := hfs f (List.mem_cons_self ..)
    have hw := ih fun g hg ↦ hfs g (List.mem_cons_of_mem f hg)
    let w := (fs.map fun g ↦ UniversalEnvelopingAlgebra.ι ℂ (DPoly 0 (by omega) g)).prod •
      vGen φ
    simp only [List.map_cons, List.prod_cons, mul_smul]; rw [mem_whittakerSpace_gNegOne_iff]
    intro k
    have hcomm : UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) k) *
        UniversalEnvelopingAlgebra.ι ℂ (DPoly 0 (by omega) f) =
        UniversalEnvelopingAlgebra.ι ℂ (DPoly 0 (by omega) f) *
          UniversalEnvelopingAlgebra.ι ℂ (D (-1) (by omega) k) +
          UniversalEnvelopingAlgebra.ι ℂ ⁅D (-1) (by omega) k, DPoly 0 (by omega) f⁆ := by
      simpa using sub_algebraMap_mul_ι (D (-1) (by omega) k) (DPoly 0 (by omega) f) 0
    have hbr : ⁅D (-1) (by omega) k, DPoly 0 (by omega) f⁆ =
        DPoly (-1) (by omega) (f * LaurentPolynomial.T k) := by
      have hbr0 := lie_D_DPoly (n := -1) (by omega) k 0 (by omega) (by omega) f
      change ⁅D (-1) (by omega) k, DPoly 0 (by omega) f⁆ =
        (0 - (-1)) • DPoly (-1) (by omega) (LaurentPolynomial.T k * f) at hbr0
      rw [hbr0, sub_neg_eq_add, zero_add, one_smul, mul_comm]
    have hact_DPoly : UniversalEnvelopingAlgebra.ι ℂ
        (DPoly (-1) (by omega) (f * LaurentPolynomial.T k)) • w = 0 := by
      have hg := laurent_eq_sum_coeff (f * LaurentPolynomial.T k)
      have hann_k : gNegOneModeFun φ (f * LaurentPolynomial.T k) = 0 := by
        rw [← laurentAct_apply, mem_laurentAnn_iff.mp hf, LinearMap.zero_apply]
      conv_lhs => rw [hg]
      rw [hDPoly_sum, map_sum, Finset.sum_smul]
      have hterm : ∀ n ∈ (f * LaurentPolynomial.T k).coeff.support,
          UniversalEnvelopingAlgebra.ι ℂ
              ((f * LaurentPolynomial.T k).coeff n • D (-1) (by omega) n) • w =
          ((f * LaurentPolynomial.T k).coeff n * gNegOneModeFun φ (LaurentPolynomial.T n)) • w :=
        fun n _ ↦ by
          rw [map_smul, smul_assoc]
          have h0 := (mem_whittakerSpace_gNegOne_iff φ w).mp hw n
          rw [gNegOneShiftedOp_def, sub_smul, algebraMap_smul, sub_eq_zero] at h0
          rw [h0, smul_smul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
      have hsum_eq : ∑ n ∈ (f * LaurentPolynomial.T k).coeff.support,
          (f * LaurentPolynomial.T k).coeff n * gNegOneModeFun φ (LaurentPolynomial.T n) =
          gNegOneModeFun φ (f * LaurentPolynomial.T k) := by
        conv_rhs => rw [hg]; simp only [map_sum, map_smul, smul_eq_mul]
      rw [hsum_eq, hann_k, zero_smul]
    rw [gNegOneShiftedOp_def, sub_smul, ← mul_smul, hcomm, add_smul, mul_smul, hbr,
      hact_DPoly, add_zero, algebraMap_smul,
      ← smul_assoc (gNegOneModeFun φ (LaurentPolynomial.T k)),
      Algebra.smul_def (gNegOneModeFun φ (LaurentPolynomial.T k))
        (UniversalEnvelopingAlgebra.ι ℂ (DPoly 0 _ f)),
      Algebra.commutes, mul_smul, ← smul_sub, ← sub_smul]
    have h0 := (mem_whittakerSpace_gNegOne_iff φ w).mp hw k
    rw [gNegOneShiftedOp_def] at h0; rw [h0, smul_zero]

end Papers.arxiv_2509_24574
