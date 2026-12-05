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

public import Papers.arxiv_2509_24574.Section3

/-!
# Simplicity Criterion for Universal Whittaker Modules $W(\mathfrak{g}_{\ge N}, \psi)$

Formalization of Proposition 3.7, Proposition 3.8, Proposition 3.9, and Theorem 3.3 of:

* Zhiqiang Li, Shaobin Tan, Qing Wang, *Whittaker modules over the loop Virasoro algebra*,
  `arXiv:2509.24574v1`.

## Main Results

* `lthAt_negOne_eq_zero_of_mem_whittakerSpace` (**Proposition 3.7**): for every $v \in
  W(\mathfrak{g}_{\ge N}, \psi)_\psi$, every PBW
  basis element $v_i$ in the support of $v$ satisfies $\mathrm{lth}_{-1}(v_i) = 0$.
* `whittakerSpace_le_span_of_two_mul_not_mem` (**Proposition 3.8**): if
  $\psi_{2N} \notin \mathcal{E}$, then $W(\mathfrak{g}_{\ge N}, \psi)_\psi \le \mathbb{C} v_\psi$.
* `whittakerSpace_le_span_of_not_mem_two_mul_sub_one` (**Proposition 3.9**):
  if $\psi_{2N} \in \mathcal{E}$ and $\psi_{2N-1} \notin \mathcal{E}$, then
  $W(\mathfrak{g}_{\ge N}, \psi)_\psi \le \mathbb{C} v_\psi$.
* `isIrreducible_universalWhittakerModule_gGe_iff` and
  `isSimpleModule_universalWhittakerModule_gGe_iff` (**Theorem 3.3**):
  for $N \ge 1$ and $\psi : \mathfrak{g}_{\ge N} \to \mathbb{C}$, $W(\mathfrak{g}_{\ge N}, \psi)$
  is simple (equivalently irreducible) if and only if $\psi_{2N-1} \notin \mathcal{E}$ or
  $\psi_{2N} \notin \mathcal{E}$.
-/

public section

namespace Papers.arxiv_2509_24574

open TauCeti.UniversalEnvelopingAlgebra
open scoped LaurentPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Elementary Sum, Commutator, and PBW Helpers -/

private lemma finsupp_sum_apply_elem {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (x : α) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma laurent_finset_sum_coeff {ι : Type*} (s : Finset ι) (g : ι → ℂ[T;T⁻¹]) (k : ℤ) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private lemma mem_supp_of_mem_sort {N : ℕ} {α : PBWMode (LtDeg N) →₀ ℕ} {x : PBWMode (LtDeg N)}
    (hx : x ∈ α.toMultiset.sort (· ≤ ·)) : x ∈ α.support :=
  (Finsupp.mem_toMultiset _ _).mp ((Multiset.mem_sort (· ≤ ·)).mp hx)

private lemma repr_support_nonempty_of_ne_zero {N : ℕ} {ψ : WhittakerFunction (gGe N)}
    {v : UniversalWhittakerModule (gGe N) ψ} (hv : v ≠ 0) :
    ((gGePBWBasis N ψ).repr v).support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr fun h ↦
    hv ((gGePBWBasis N ψ).repr.injective (h.trans (map_zero _).symm))

private lemma lth_le_of_pbwGt_max {N : ℕ} {α α₁ : PBWMode (LtDeg N) →₀ ℕ}
    (hmax : α ≠ α₁ → pbwGt α₁ α) : lth α ≤ lth α₁ := by
  by_cases h : α = α₁
  · subst h; exact le_rfl
  · rcases hmax h with h1 | ⟨h1, _⟩ <;> omega

private lemma modeSetAt_mem_support {N : ℕ} {α : PBWMode (LtDeg N) →₀ ℕ} {d : LtDeg N} {r : ℤ}
    (hr : r ∈ modeSetAt α d) : ⟨d, r⟩ ∈ α.support := by
  simp only [modeSetAt_def, Finset.mem_image, Finset.mem_filter] at hr
  rcases hr with ⟨p, ⟨hp, hpd⟩, hpm⟩; exact (PBWMode.ext hpd hpm : p = ⟨d, r⟩) ▸ hp

private lemma basis_repr_expansion {N : ℕ} (ψ : WhittakerFunction (gGe N))
    (v : UniversalWhittakerModule (gGe N) ψ) :
    v = ∑ α ∈ ((gGePBWBasis N ψ).repr v).support,
      ((gGePBWBasis N ψ).repr v α) • gGePBWBasis N ψ α := by
  conv_lhs => rw [← (gGePBWBasis N ψ).linearCombination_repr v, Finsupp.linearCombination_apply]
  rfl

private lemma list_count_eq_sum_ite {α : Type*} [DecidableEq α] (l : List α) (p : α) :
    (∑ j : Fin l.length, if l.get j = p then (1 : ℂ) else 0) = (l.count p : ℂ) := by
  induction l with
  | nil => simp
  | cons a tl ihl =>
    change (∑ j : Fin (tl.length + 1), if (a :: tl).get j = p then (1 : ℂ) else 0) = _
    rw [Fin.sum_univ_succ]; simp only [List.get_eq_getElem] at ihl
    simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, List.count_cons, beq_iff_eq]; rw [ihl]
    by_cases hap : a = p <;> simp [hap, add_comm]

private lemma sum_fin_support_eq {N : ℕ} (α : PBWMode (LtDeg N) →₀ ℕ) (g : PBWMode (LtDeg N) → ℂ) :
    (∑ j : Fin (α.toMultiset.sort (· ≤ ·)).length, g ((α.toMultiset.sort (· ≤ ·)).get j)) =
      ∑ p ∈ α.support, (α p : ℂ) * g p := by
  let w := α.toMultiset.sort (· ≤ ·)
  have hsplit_j : ∀ j : Fin w.length,
      g (w.get j) = ∑ p ∈ α.support, (if w.get j = p then (1 : ℂ) else 0) * g p := fun j ↦ by
    rw [Finset.sum_eq_single (w.get j)]
    · simp
    · intro p _ hp_ne; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hp_ne)), zero_mul]
    · intro hnot; exact absurd (mem_supp_of_mem_sort (List.get_mem w j)) hnot
  change (∑ j : Fin w.length, g (w.get j)) = _
  rw [Finset.sum_congr rfl (fun j _ ↦ hsplit_j j), Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_mul, list_count_eq_sum_ite w p]; congr 2; dsimp only [w]
  rw [← Multiset.coe_count, Multiset.sort_eq, Finsupp.count_toMultiset]

private lemma sum_fin_modeAt_eq {N : ℕ} (α : PBWMode (LtDeg N) →₀ ℕ) (d : LtDeg N) (g : ℤ → ℂ) :
    (∑ j : Fin (α.toMultiset.sort (· ≤ ·)).length,
      if ((α.toMultiset.sort (· ≤ ·)).get j).deg = d then
        g ((α.toMultiset.sort (· ≤ ·)).get j).mode else 0) =
      ∑ r ∈ modeSetAt α d, (α ⟨d, r⟩ : ℂ) * g r := by
  let w := α.toMultiset.sort (· ≤ ·)
  have hsplit_j : ∀ j : Fin w.length,
      (if (w.get j).deg = d then g (w.get j).mode else 0) =
      ∑ r ∈ modeSetAt α d, (if w.get j = ⟨d, r⟩ then (1 : ℂ) else 0) * g r := by
    intro j; by_cases hdeg : (w.get j).deg = d
    · have hj_mem : (w.get j).mode ∈ modeSetAt α d := by
        simp only [modeSetAt_def, Finset.mem_image, Finset.mem_filter]
        exact ⟨w.get j, ⟨mem_supp_of_mem_sort (List.get_mem w j), hdeg⟩, rfl⟩
      rw [Finset.sum_eq_single (w.get j).mode]
      · have hjeq : w.get j = ⟨d, (w.get j).mode⟩ := PBWMode.ext hdeg rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdeg h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hjeq h), one_mul]
      · intro r _ hr_ne
        have hj_ne : w.get j ≠ ⟨d, r⟩ := fun h ↦ hr_ne (congrArg PBWMode.mode h).symm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne), zero_mul]
      · intro hnot; exact absurd hj_mem hnot
    · simp only [hdeg, ↓reduceIte]; refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
      have hj_ne : w.get j ≠ ⟨d, r⟩ := fun h ↦ hdeg (congrArg PBWMode.deg h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne), zero_mul]
  change (∑ j : Fin w.length, if (w.get j).deg = d then g (w.get j).mode else 0) = _
  rw [Finset.sum_congr rfl (fun j _ ↦ hsplit_j j), Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_mul, list_count_eq_sum_ite w ⟨d, r⟩]; congr 2; dsimp only [w]
  rw [← Multiset.coe_count, Multiset.sort_eq, Finsupp.count_toMultiset]

private lemma lie_D_gLtBasis {N : ℕ} (m : ℤ) (hm : 0 ≤ m) (k : ℤ) (y : PBWMode (LtDeg N)) :
    ⁅D m (by omega) k, (gLtBasis N y : LoopWitt)⁆ =
      ((y.deg.1 - m : ℤ) : ℂ) • D (m + y.deg.1) (by have := y.deg.2.1; omega) (k + y.mode) := by
  rw [coe_gLtBasis, lie_D]; have hge : -1 ≤ m + y.deg.1 := by have := y.deg.2.1; omega
  simp only [hge, ↓reduceDIte]; rw [← Int.cast_smul_eq_zsmul ℂ]

private lemma toFinsupp_sort_split {N : ℕ} (α : PBWMode (LtDeg N) →₀ ℕ)
    (j : Fin (α.toMultiset.sort (· ≤ ·)).length) :
    let w := α.toMultiset.sort (· ≤ ·)
    α = Multiset.toFinsupp ((w.take j : List _) : Multiset (PBWMode (LtDeg N))) +
        (Finsupp.single (w.get j) 1 +
          Multiset.toFinsupp ((w.drop (j + 1) : List _) : Multiset (PBWMode (LtDeg N)))) := by
  intro w; have hw_split : w = w.take j ++ (w.get j :: w.drop (j + 1)) := by simp [w]
  have hms : (w : Multiset (PBWMode (LtDeg N))) = ((w.take j : List _) : Multiset _) +
      ({w.get j} + ((w.drop (j + 1) : List _) : Multiset _)) := by
    conv_lhs => rw [hw_split, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
  have hms_w : (w : Multiset (PBWMode (LtDeg N))) = α.toMultiset := Multiset.sort_eq _ _
  conv_lhs => rw [← Finsupp.toMultiset_toFinsupp α, ← hms_w, hms, map_add, map_add,
    Multiset.toFinsupp_singleton]

private lemma pbwMonomial_take_drop_eq_gGePBWBasis_sub {N : ℕ}
    (ψ : WhittakerFunction (gGe N)) (α : PBWMode (LtDeg N) →₀ ℕ)
    (j : Fin (α.toMultiset.sort (· ≤ ·)).length) :
    pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt))
        ((α.toMultiset.sort (· ≤ ·)).take j ++ (α.toMultiset.sort (· ≤ ·)).drop (j + 1)) •
      whittakerGen (gGe N) ψ =
    gGePBWBasis N ψ (α - Finsupp.single ((α.toMultiset.sort (· ≤ ·)).get j) 1) := by
  let w := α.toMultiset.sort (· ≤ ·)
  have hw_pair : w.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ (· ≤ ·)
  have hsub_w : (w.take j ++ w.drop (j + 1)).Sublist w := by
    have hw_split : w = w.take j ++ (w.get j :: w.drop (j + 1)) := by simp [w]
    conv_rhs => rw [hw_split]
    exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons _ (List.Sublist.refl _))
  have hsub_eq : Multiset.toFinsupp ((w.take j ++ w.drop (j + 1) : List _) :
      Multiset (PBWMode (LtDeg N))) = α - Finsupp.single (w.get j) 1 := by
    convert toFinsupp_sort_take_append_drop α j
  rw [pbwMonomial_sublist_eq_gGePBWBasis ψ hw_pair hsub_w, hsub_eq]

private lemma ι_D_mul_ι_gLtBasis {N : ℕ} {d : ℤ} (hd : 0 ≤ d) (l : ℤ)
    (x : PBWMode (LtDeg N)) (hx : 0 ≤ x.deg.1) :
    UniversalEnvelopingAlgebra.ι ℂ (D d (by omega) l) *
      UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) =
    UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) *
      UniversalEnvelopingAlgebra.ι ℂ (D d (by omega) l) +
    ((x.deg.1 - d : ℤ) : ℂ) •
      UniversalEnvelopingAlgebra.ι ℂ (D (d + x.deg.1) (by omega) (l + x.mode)) := by
  have hlie : UniversalEnvelopingAlgebra.ι ℂ (D d (by omega) l) *
        UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) -
      UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) *
        UniversalEnvelopingAlgebra.ι ℂ (D d (by omega) l) =
      UniversalEnvelopingAlgebra.ι ℂ ⁅D d (by omega) l, (gLtBasis N x : LoopWitt)⁆ := by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
  rw [lie_D_gLtBasis d hd l x, map_smul] at hlie; rw [add_comm]
  exact sub_eq_iff_eq_add.mp hlie

private lemma gGeShiftedOp_mul_ι_gLtBasis {N : ℕ} (ψ : WhittakerFunction (gGe N))
    {d : ℤ} (hdN : (N : ℤ) ≤ d) (l : ℤ) (x : PBWMode (LtDeg N)) (hx : 0 ≤ x.deg.1) :
    gGeShiftedOp N ψ d hdN l * UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) =
    UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) * gGeShiftedOp N ψ d hdN l +
    ((x.deg.1 - d : ℤ) : ℂ) •
      UniversalEnvelopingAlgebra.ι ℂ (D (d + x.deg.1) (by omega) (l + x.mode)) := by
  simp only [gGeShiftedOp_def, sub_mul, mul_sub, Algebra.algebraMap_eq_smul_one,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
  rw [ι_D_mul_ι_gLtBasis (by omega) l x hx]; abel

private lemma gGeShiftedOp_smul_eq_zero_of_mem_whittakerSpace {N : ℕ}
    (ψ : WhittakerFunction (gGe N)) {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ)
    {v : UniversalWhittakerModule (gGe N) ψ}
    (hv : v ∈ whittakerSpace (gGe N) ψ (UniversalWhittakerModule (gGe N) ψ)) :
    gGeShiftedOp N ψ m hmN k • v = 0 := by
  have hact := hv ⟨D m (by omega) k, D_mem_gGe (by omega) hmN k⟩
  rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hact
  rw [gGeShiftedOp_def, sub_smul, algebraMap_smul, gGeModeFun_T, hact, sub_self]

/-! ### 2. Proposition 3.7 -/

/-- **Proposition 3.7 (Claim)**: if $v \in W(\mathfrak{g}_{\ge N},
\psi)$ has some PBW basis vector $v_i$ in its support with $\mathrm{lth}_{-1}(v_i) \ge 1$, then
there exists $k \in \mathbb{Z}$ such that $(\mathrm{D}(N, k) - \psi_N(t^k)) \cdot v \neq 0$. -/
theorem shifted_smul_ne_zero_of_exists_lthAt_negOne_pos {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) (v : UniversalWhittakerModule (gGe N) ψ)
    (hex : ∃ α ∈ ((gGePBWBasis N ψ).repr v).support,
      0 < lthAt α ⟨-1, by omega, by omega⟩) :
    ∃ k : ℤ, gGeShiftedOp N ψ (N : ℤ) le_rfl k • v ≠ 0 := by
  let dNegOne : LtDeg N := ⟨-1, by omega, by omega⟩
  let dTop : LtDeg N := ⟨(N : ℤ) - 1, by omega, by omega⟩
  let suppV := ((gGePBWBasis N ψ).repr v).support
  let S_pos := suppV.filter (fun α ↦ 0 < lthAt α dNegOne)
  have hS_pos : S_pos.Nonempty := by
    obtain ⟨α, hα, hpos⟩ := hex; exact ⟨α, Finset.mem_filter.mpr ⟨hα, hpos⟩⟩
  obtain ⟨α₁, hα₁_mem, hα₁_max⟩ := exists_pbwGt_max_of_nonempty hS_pos
  obtain ⟨hα₁_supp, hα₁_pos⟩ := Finset.mem_filter.mp hα₁_mem
  obtain ⟨r₀, hr₀_supp⟩ := mem_degSet_iff.mp (lthAt_pos_iff_mem_degSet.mp hα₁_pos)
  have hr₀_mode : r₀ ∈ modeSetAt α₁ dNegOne := by
    simp only [modeSetAt_def, Finset.mem_image, Finset.mem_filter]
    exact ⟨⟨dNegOne, r₀⟩, ⟨hr₀_supp, rfl⟩, rfl⟩
  let M_avoid : Finset ℤ := (suppV.biUnion modeSet).image (fun m ↦ m - r₀)
  obtain ⟨k, hk_not_mem⟩ := Infinite.exists_notMem_finset M_avoid
  have hk_avoid : ∀ α ∈ suppV, k + r₀ ∉ modeSet α := fun α hα hkr ↦ hk_not_mem
    (Finset.mem_image.mpr ⟨k + r₀, Finset.mem_biUnion.mpr ⟨α, hα, hkr⟩, by ring⟩)
  refine ⟨k, fun hzero ↦ ?_⟩
  let w₀ : PBWMode (LtDeg N) →₀ ℕ :=
    α₁ - Finsupp.single ⟨dNegOne, r₀⟩ 1 + Finsupp.single ⟨dTop, k + r₀⟩ 1
  have hr₀_pos : 1 ≤ α₁ ⟨dNegOne, r₀⟩ :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hr₀_supp)
  have hkr_mode_w₀ : k + r₀ ∈ modeSet w₀ :=
    mem_modeSet_iff.mpr ⟨dTop, Finsupp.mem_support_iff.mpr (by simp [w₀])⟩
  have hlth_w₀ : lth w₀ = lth α₁ := by
    have hsub := congrArg lth (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hr₀_pos))
    simpa [w₀, lth_add, lth_single] using hsub
  have hcoord := congrArg (fun u ↦ (gGePBWBasis N ψ).repr u w₀) hzero
  conv_lhs at hcoord => rw [basis_repr_expansion ψ v]
  rw [Finset.smul_sum, map_sum, finsupp_sum_apply_elem, map_zero, Finsupp.zero_apply] at hcoord
  have hterm_val : ∀ α ∈ suppV,
      ((gGePBWBasis N ψ).repr
        (gGeShiftedOp N ψ (N : ℤ) le_rfl k •
          (((gGePBWBasis N ψ).repr v α) • gGePBWBasis N ψ α))) w₀ =
      if α = α₁ then
        ((gGePBWBasis N ψ).repr v α₁) * (-(α₁ ⟨dNegOne, r₀⟩ : ℂ) * ((N : ℤ) + 1 : ℂ))
      else 0 := by
    intro α hα; rw [smul_comm, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hα_eq : α = α₁
    · subst hα_eq
      have hmain := (shifted_smul_gGePBWBasis_of_lthAt_negOne_pos hN ψ k hα₁_pos).2.1 r₀ hr₀_mode
      simp only [↓reduceIte, gGeShiftedOp_def]
      exact congrArg (((gGePBWBasis N ψ).repr v α) * ·) hmain
    · simp only [hα_eq, ↓reduceIte]
      have hnot_supp :
          w₀ ∉ ((gGePBWBasis N ψ).repr
            (gGeShiftedOp N ψ (N : ℤ) le_rfl k • gGePBWBasis N ψ α)).support := by
        intro hw₀_supp
        by_cases hα_neg0 : lthAt α ⟨-1, by omega, by omega⟩ = 0
        · exact hk_avoid α hα ((mem_support_shifted_smul_gGePBWBasis_of_lthAt_negOne_eq_zero
            hN ψ k hα_neg0 hw₀_supp).2.2 hkr_mode_w₀)
        · have hα_pos : 0 < lthAt α dNegOne := Nat.pos_of_ne_zero hα_neg0
          have hlth_le : lth α ≤ lth α₁ :=
            lth_le_of_pbwGt_max (hα₁_max α (Finset.mem_filter.mpr ⟨hα, hα_pos⟩))
          rcases (shifted_smul_gGePBWBasis_of_lthAt_negOne_pos hN ψ k hα_pos).2.2 w₀ hw₀_supp
            with ⟨r, hr_mode, hw₀_eq⟩ | hlt_len
          · have hr_pos : 1 ≤ α ⟨dNegOne, r⟩ := Nat.one_le_iff_ne_zero.mpr
              (Finsupp.mem_support_iff.mp (modeSetAt_mem_support hr_mode))
            have hkr_in : k + r₀ ∈ modeSet (α - Finsupp.single ⟨dNegOne, r⟩ 1 +
                Finsupp.single ⟨dTop, k + r⟩ 1) := hw₀_eq ▸ hkr_mode_w₀
            rcases mem_modeSet_iff.mp hkr_in with ⟨d, hd_supp⟩
            rcases Finset.mem_union.mp (Finsupp.support_add hd_supp) with hd_left | hd_right
            · exact hk_avoid α hα (mem_modeSet_iff.mpr ⟨d, Finsupp.support_tsub hd_left⟩)
            · have hp_eq := Finset.mem_singleton.mp (Finsupp.support_single_subset hd_right)
              have hr_eq : r = r₀ := by
                have hm : k + r₀ = k + r := congrArg PBWMode.mode hp_eq; omega
              subst r
              have hα_eq' : α = α₁ := by
                ext p
                by_cases hp : p = ⟨dTop, k + r₀⟩
                · subst hp
                  have h1 : α ⟨dTop, k + r₀⟩ = 0 := Finsupp.notMem_support_iff.mp fun h ↦
                    hk_avoid α hα (mem_modeSet_iff.mpr ⟨dTop, h⟩)
                  have h2 : α₁ ⟨dTop, k + r₀⟩ = 0 := Finsupp.notMem_support_iff.mp fun h ↦
                    hk_avoid α₁ hα₁_supp (mem_modeSet_iff.mpr ⟨dTop, h⟩)
                  omega
                · have hcoord_w := congrArg (fun f : PBWMode (LtDeg N) →₀ ℕ ↦ f p) hw₀_eq
                  dsimp only [w₀, dNegOne, dTop] at hcoord_w
                  have hp' :
                      (⟨⟨(N : ℤ) - 1, by omega, by omega⟩, k + r₀⟩ : PBWMode (LtDeg N)) ≠ p :=
                    Ne.symm hp
                  by_cases hp0 : (⟨⟨-1, by omega, by omega⟩, r₀⟩ : PBWMode (LtDeg N)) = p
                  · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, hp0,
                      hp', ↓reduceIte, add_zero] at hcoord_w
                    have h1 := hr₀_pos; dsimp only [dNegOne] at h1; rw [hp0] at h1
                    have h2 := hr_pos; dsimp only [dNegOne] at h2; rw [hp0] at h2
                    exact (((Nat.sub_eq_iff_eq_add h1).mp hcoord_w).trans
                      (Nat.sub_add_cancel h2)).symm
                  · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, hp0,
                      hp', ↓reduceIte, add_zero, tsub_zero] at hcoord_w; exact hcoord_w.symm
              exact hα_eq hα_eq'
          · omega
      rw [Finsupp.notMem_support_iff.mp hnot_supp, mul_zero]
  rw [Finset.sum_congr rfl hterm_val, Finset.sum_ite_eq' suppV α₁] at hcoord
  simp only [hα₁_supp, ↓reduceIte] at hcoord
  have hc1 : (gGePBWBasis N ψ).repr v α₁ ≠ 0 := Finsupp.mem_support_iff.mp hα₁_supp
  have hc2 : ((α₁ ⟨dNegOne, r₀⟩ : ℤ) : ℂ) ≠ 0 :=
    by exact_mod_cast (by omega : (α₁ ⟨dNegOne, r₀⟩ : ℤ) ≠ 0)
  have hc3 : ((N : ℤ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : (N : ℤ) + 1 ≠ 0)
  exact mul_ne_zero hc1 (mul_ne_zero (neg_ne_zero.mpr hc2) hc3) hcoord

/-- **Proposition 3.7**: for every Whittaker vector
$v \in W(\mathfrak{g}_{\ge N}, \psi)_\psi$, every PBW basis element $v_i$ in the support of $v$
satisfies $\mathrm{lth}_{-1}(v_i) = 0$. -/
theorem lthAt_negOne_eq_zero_of_mem_whittakerSpace {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) {v : UniversalWhittakerModule (gGe N) ψ}
    (hv : v ∈ whittakerSpace (gGe N) ψ (UniversalWhittakerModule (gGe N) ψ))
    {α : PBWMode (LtDeg N) →₀ ℕ} (hα : α ∈ ((gGePBWBasis N ψ).repr v).support) :
    lthAt α ⟨-1, by omega, by omega⟩ = 0 := by
  by_contra hne; obtain ⟨k, hk⟩ := shifted_smul_ne_zero_of_exists_lthAt_negOne_pos hN ψ v
    ⟨α, hα, Nat.pos_of_ne_zero hne⟩
  exact hk (gGeShiftedOp_smul_eq_zero_of_mem_whittakerSpace ψ le_rfl k hv)

/-! ### 3. Action and Sublist Lemmas for Propositions 3.8 and 3.9 -/

private lemma ι_D_smul_pbwMonomial_eq_zero_of_ge_two_mul_add_one {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) {d : ℤ} (hd : 2 * (N : ℤ) + 1 ≤ d) (l : ℤ)
    (u : List (PBWMode (LtDeg N))) (hu : ∀ x ∈ u, 0 ≤ x.deg.1) :
    UniversalEnvelopingAlgebra.ι ℂ (D d (by omega) l) •
        (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) u •
          whittakerGen (gGe N) ψ) = 0 := by
  induction u generalizing d l with
  | nil =>
    have hact := whittakerGen_mem_whittakerSpace (gGe N) ψ
      ⟨D d (by omega) l, D_mem_gGe (by omega) (by omega) l⟩
    rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket] at hact
    rw [pbwMonomial_nil, one_smul, hact, ← gGeModeFun_T N ψ d (by omega) l,
      gGeModeFun_eq_zero_of_ge_two_mul_add_one hN ψ hd, LinearMap.zero_apply, zero_smul]
  | cons x xs ih =>
    have hx0 : 0 ≤ x.deg.1 := hu x (List.mem_cons_self ..)
    have hxs0 : ∀ z ∈ xs, 0 ≤ z.deg.1 := fun z hz ↦ hu z (List.mem_cons_of_mem x hz)
    simp only [pbwMonomial_cons]
    rw [← mul_smul, ← mul_assoc, ι_D_mul_ι_gLtBasis (by omega) l x hx0, add_mul, add_smul,
      mul_assoc (UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt)),
      mul_smul, mul_smul, ih hd l hxs0, smul_zero, smul_mul_assoc, smul_assoc, mul_smul,
      ih (by omega) (l + x.mode) hxs0, smul_zero, add_zero]

private lemma gGeShiftedOp_smul_pbwMonomial_mem_strictSublist {N : ℕ}
    (ψ : WhittakerFunction (gGe N)) {d : ℤ} (hdN : (N : ℤ) ≤ d) (l : ℤ)
    (u : List (PBWMode (LtDeg N))) (hu : ∀ x ∈ u, 0 ≤ x.deg.1) :
    gGeShiftedOp N ψ d hdN l •
        (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) u •
          whittakerGen (gGe N) ψ) ∈
      Submodule.span ℂ {v | ∃ u' : List (PBWMode (LtDeg N)),
        u'.Sublist u ∧ u'.length < u.length ∧
        v = pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) u' •
          whittakerGen (gGe N) ψ} := by
  induction u generalizing d l with
  | nil =>
    rw [pbwMonomial_nil, one_smul, gGeShiftedOp_smul_whittakerGen]; exact Submodule.zero_mem _
  | cons x xs ih =>
    have hx0 : 0 ≤ x.deg.1 := hu x (List.mem_cons_self ..)
    have hxs0 : ∀ z ∈ xs, 0 ≤ z.deg.1 := fun z hz ↦ hu z (List.mem_cons_of_mem x hz)
    simp only [pbwMonomial_cons]
    rw [← mul_smul, ← mul_assoc, gGeShiftedOp_mul_ι_gLtBasis ψ hdN l x hx0, add_mul, add_smul,
      mul_assoc (UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt)),
      mul_smul, mul_smul, smul_mul_assoc, smul_assoc, mul_smul]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.span_induction (p := fun v _ ↦
          UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) • v ∈ _) ?_ (by simp)
        (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [smul_add]; exact Submodule.add_mem _ hv₁ hv₂)
        (fun c v₁ _ hv₁ ↦ by rw [smul_comm]; exact Submodule.smul_mem _ c hv₁) (ih hdN l hxs0)
      rintro _ ⟨u', hu', hu'_len, rfl⟩
      rw [← mul_smul, ← pbwMonomial_cons ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt))]
      exact Submodule.subset_span ⟨x :: u', List.Sublist.cons_cons x hu',
        by simp only [List.length_cons]; omega, rfl⟩
    · refine Submodule.smul_mem _ ((x.deg.1 - d : ℤ) : ℂ) (Submodule.span_mono ?_
        (ι_D_smul_pbwMonomial_of_nonneg ψ (by omega : (N : ℤ) ≤ d + x.deg.1) (l + x.mode) xs hxs0))
      rintro v ⟨u', hu', rfl⟩; have hu'_len := hu'.length_le
      exact ⟨u', List.Sublist.cons x hu', by simp only [List.length_cons]; omega, rfl⟩

private lemma gGeShiftedOp_smul_pbwMonomial_ge_two_mul {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) {d : ℤ} (hd : 2 * (N : ℤ) ≤ d) (l : ℤ)
    (u : List (PBWMode (LtDeg N))) (hu : ∀ x ∈ u, 0 ≤ x.deg.1) :
    let dZero : LtDeg N := ⟨0, by omega, by omega⟩
    gGeShiftedOp N ψ d (by omega) l •
        (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) u •
          whittakerGen (gGe N) ψ) ∈
      Submodule.span ℂ {v | ∃ u' : List (PBWMode (LtDeg N)),
        u'.Sublist u ∧ u'.length < u.length ∧
        lthAt (Multiset.toFinsupp (u' : Multiset (PBWMode (LtDeg N)))) dZero <
          lthAt (Multiset.toFinsupp (u : Multiset (PBWMode (LtDeg N)))) dZero ∧
        v = pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) u' •
          whittakerGen (gGe N) ψ} := by
  dsimp only; let dZero : LtDeg N := ⟨0, by omega, by omega⟩
  induction u generalizing d l with
  | nil =>
    rw [pbwMonomial_nil, one_smul, gGeShiftedOp_smul_whittakerGen]; exact Submodule.zero_mem _
  | cons x xs ih =>
    have hx0 : 0 ≤ x.deg.1 := hu x (List.mem_cons_self ..)
    have hxs0 : ∀ z ∈ xs, 0 ≤ z.deg.1 := fun z hz ↦ hu z (List.mem_cons_of_mem x hz)
    simp only [pbwMonomial_cons]
    rw [← mul_smul, ← mul_assoc, gGeShiftedOp_mul_ι_gLtBasis ψ (by omega) l x hx0, add_mul,
      add_smul, mul_assoc (UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt)),
      mul_smul, mul_smul, smul_mul_assoc, smul_assoc, mul_smul]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.span_induction (p := fun v _ ↦
          UniversalEnvelopingAlgebra.ι ℂ (gLtBasis N x : LoopWitt) • v ∈ _) ?_ (by simp)
        (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [smul_add]; exact Submodule.add_mem _ hv₁ hv₂)
        (fun c v₁ _ hv₁ ↦ by rw [smul_comm]; exact Submodule.smul_mem _ c hv₁) (ih hd l hxs0)
      rintro _ ⟨u', hu', hu'_len, hu'_d0, rfl⟩
      rw [← mul_smul, ← pbwMonomial_cons ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt))]
      refine Submodule.subset_span ⟨x :: u', List.Sublist.cons_cons x hu',
        by simp only [List.length_cons]; omega, ?_, rfl⟩
      rw [← Multiset.cons_coe, ← Multiset.cons_coe, ← Multiset.singleton_add,
        ← Multiset.singleton_add, map_add, map_add, Multiset.toFinsupp_singleton,
        lthAt_add, lthAt_add]; omega
    · by_cases hx_zero : x.deg.1 = 0
      · have hx_eq : x.deg = dZero := Subtype.ext hx_zero
        refine Submodule.smul_mem _ ((x.deg.1 - d : ℤ) : ℂ) (Submodule.span_mono ?_
          (ι_D_smul_pbwMonomial_of_nonneg ψ (by omega : (N : ℤ) ≤ d + x.deg.1)
            (l + x.mode) xs hxs0))
        rintro v ⟨u', hu', rfl⟩
        have hu'_len := hu'.length_le; have hu'_le := toFinsupp_coe_le_of_sublist hu'
        have hu'_d0 : lthAt (Multiset.toFinsupp (u' : Multiset (PBWMode (LtDeg N)))) dZero ≤
            lthAt (Multiset.toFinsupp (xs : Multiset (PBWMode (LtDeg N)))) dZero := by
          simp only [lthAt_def, Finsupp.sum]
          exact le_trans (Finset.sum_le_sum_of_subset (Finsupp.support_mono hu'_le))
            (Finset.sum_le_sum fun p _ ↦ by split_ifs <;> [exact hu'_le p; exact le_rfl])
        refine ⟨u', List.Sublist.cons x hu', by simp only [List.length_cons]; omega, ?_, rfl⟩
        rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
          lthAt_add, lthAt_single]
        have hd0 : (⟨0, by omega, by omega⟩ : LtDeg N) = dZero := rfl
        rw [hd0]; simp only [hx_eq, ↓reduceIte]; omega
      · have hx0' : 0 ≤ (x.deg : ℤ) := hx0; have hx_ne' : (x.deg : ℤ) ≠ 0 := hx_zero
        rw [ι_D_smul_pbwMonomial_eq_zero_of_ge_two_mul_add_one hN ψ (by omega) (l + x.mode) xs hxs0,
          smul_zero]; exact Submodule.zero_mem _

private lemma shifted_smul_gGePBWBasis_eq_zero_of_min_deg {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ)
    {α : PBWMode (LtDeg N) →₀ ℕ} (hnonneg : ∀ p ∈ α.support, 0 ≤ p.deg.1)
    (hmin : ∀ p ∈ α.support, 2 * (N : ℤ) + 1 ≤ m + p.deg.1) :
    gGeShiftedOp N ψ m hmN k • gGePBWBasis N ψ α = 0 := by
  let w := α.toMultiset.sort (· ≤ ·)
  have hw_nonneg : ∀ x ∈ w, 0 ≤ x.deg.1 := fun x hx ↦ hnonneg x (mem_supp_of_mem_sort hx)
  rw [gGeShiftedOp_def, shifted_smul_gGePBWBasis_eq_sum ψ hmN k α]
  refine Finset.sum_eq_zero fun j _ ↦ ?_; let y : PBWMode (LtDeg N) := w.get j
  rw [lie_D_gLtBasis m (by omega) k y, map_smul (UniversalEnvelopingAlgebra.ι ℂ),
    smul_assoc, smul_comm (pbwMonomial _ _ _ (w.take j)),
    ι_D_smul_pbwMonomial_eq_zero_of_ge_two_mul_add_one hN ψ
      (hmin y (mem_supp_of_mem_sort (List.get_mem w j))) (k + y.mode)
      (w.drop (j + 1)) (fun z hz ↦ hw_nonneg z (List.mem_of_mem_drop hz))]
  simp only [smul_zero]

private lemma take_shifted_drop_coord_eq_zero {N : ℕ}
    (ψ : WhittakerFunction (gGe N)) {d : ℤ} (hdN : (N : ℤ) ≤ d) (l : ℤ)
    (w : List (PBWMode (LtDeg N))) (hw_pair : w.Pairwise (· ≤ ·))
    (j : Fin w.length) (c : ℂ) (v_target : PBWMode (LtDeg N) →₀ ℕ)
    (P : (PBWMode (LtDeg N) →₀ ℕ) → Prop)
    (hdrop : gGeShiftedOp N ψ d hdN l •
        (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)) •
          whittakerGen (gGe N) ψ) ∈
      Submodule.span ℂ {v | ∃ u' : List (PBWMode (LtDeg N)),
        u'.Sublist (w.drop (j + 1)) ∧ P (Multiset.toFinsupp
          ((w.take j ++ u' : List (PBWMode (LtDeg N))) : Multiset (PBWMode (LtDeg N)))) ∧
        v = pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) u' •
          whittakerGen (gGe N) ψ})
    (hnotP : ¬ P v_target) :
    ((gGePBWBasis N ψ).repr
      (c • (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) •
        (gGeShiftedOp N ψ d hdN l •
          (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)) •
            whittakerGen (gGe N) ψ))))) v_target = 0 := by
  rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  suffices h0 : ((gGePBWBasis N ψ).repr
      (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) •
        (gGeShiftedOp N ψ d hdN l •
          (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)) •
            whittakerGen (gGe N) ψ)))) v_target = 0 by rw [h0, mul_zero]
  by_contra hne
  have hmem : pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) •
      (gGeShiftedOp N ψ d hdN l •
        (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)) •
          whittakerGen (gGe N) ψ)) ∈
      Submodule.span ℂ {u | ∃ γ : PBWMode (LtDeg N) →₀ ℕ, P γ ∧ u = gGePBWBasis N ψ γ} := by
    refine Submodule.span_induction (p := fun v _ ↦
        pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) • v ∈ _)
      ?_ (by simp)
      (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [smul_add]; exact Submodule.add_mem _ hv₁ hv₂)
      (fun s v₁ _ hv₁ ↦ by rw [smul_comm]; exact Submodule.smul_mem _ s hv₁) hdrop
    rintro _ ⟨u', hu', hP, rfl⟩; rw [← mul_smul, ← pbwMonomial_append]
    have hsub_w : (w.take j ++ u').Sublist w := by
      have hw_split : w = w.take j ++ (w.get j :: w.drop (j + 1)) := by simp
      conv_rhs => rw [hw_split]
      exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons _ hu')
    rw [pbwMonomial_sublist_eq_gGePBWBasis ψ hw_pair hsub_w]
    exact Submodule.subset_span ⟨_, hP, rfl⟩
  exact hnotP (mem_support_repr_span_gGePBWBasis ψ hmem (Finsupp.mem_support_iff.mpr hne))

private lemma lie_D_gLtBasis_split_coord {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ)
    (α target : PBWMode (LtDeg N) →₀ ℕ)
    (w : List (PBWMode (LtDeg N))) (hw : w = α.toMultiset.sort (· ≤ ·))
    (j : Fin w.length)
    (hm_y : (N : ℤ) ≤ m + (w.get j).deg.1)
    (herr_zero :
      ((gGePBWBasis N ψ).repr
        ((((w.get j).deg.1 - m : ℤ) : ℂ) •
          (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) •
            (gGeShiftedOp N ψ (m + (w.get j).deg.1) hm_y (k + (w.get j).mode) •
              (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)) •
                whittakerGen (gGe N) ψ))))) target = 0) :
    ((gGePBWBasis N ψ).repr
      (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) •
        (UniversalEnvelopingAlgebra.ι ℂ
            ⁅D m (by omega) k, (gLtBasis N (w.get j) : LoopWitt)⁆ •
          (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)) •
            whittakerGen (gGe N) ψ)))) target =
    if α - Finsupp.single (w.get j) 1 = target then
      (((w.get j).deg.1 - m : ℤ) : ℂ) *
        gGeModeFun N ψ (m + (w.get j).deg.1) hm_y (LaurentPolynomial.T (k + (w.get j).mode))
    else 0 := by
  subst hw; let y : PBWMode (LtDeg N) := (α.toMultiset.sort (· ≤ ·)).get j
  have hy_pos : -1 ≤ m + y.deg.1 := by have := hm_y; dsimp only [y]; omega
  have hsplit :
      UniversalEnvelopingAlgebra.ι ℂ (D (m + y.deg.1) hy_pos (k + y.mode)) =
        gGeShiftedOp N ψ (m + y.deg.1) hm_y (k + y.mode) +
          algebraMap ℂ (UniversalEnvelopingAlgebra ℂ LoopWitt)
            (gGeModeFun N ψ (m + y.deg.1) hm_y (LaurentPolynomial.T (k + y.mode))) :=
    (sub_add_cancel _ _).symm
  rw [lie_D_gLtBasis m (by omega) k y, map_smul (UniversalEnvelopingAlgebra.ι ℂ),
    smul_assoc, smul_comm (pbwMonomial _ _ _ ((α.toMultiset.sort (· ≤ ·)).take j)), hsplit,
    add_smul, smul_add, smul_add, algebraMap_smul,
    smul_comm (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt))
        ((α.toMultiset.sort (· ≤ ·)).take j))
      (gGeModeFun _ _ _ _ _),
    ← mul_smul (pbwMonomial _ _ _ ((α.toMultiset.sort (· ≤ ·)).take j))
      (pbwMonomial _ _ _ ((α.toMultiset.sort (· ≤ ·)).drop (j + 1))),
    ← pbwMonomial_append, LinearEquiv.map_add, Finsupp.add_apply, herr_zero, zero_add,
    pbwMonomial_take_drop_eq_gGePBWBasis_sub ψ α j,
    LinearEquiv.map_smul, LinearEquiv.map_smul, (gGePBWBasis N ψ).repr_self,
    Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  split_ifs <;> ring

private lemma shifted_smul_gGePBWBasis_coord_at_min_deg {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ)
    (d_min : LtDeg N) (hd_min : 0 ≤ d_min.1)
    {α : PBWMode (LtDeg N) →₀ ℕ} (hmin : ∀ p ∈ α.support, d_min.1 ≤ p.deg.1)
    (hm_bound : 2 * (N : ℤ) ≤ m + d_min.1)
    {ω₀ : PBWMode (LtDeg N) →₀ ℕ} (hω₀_len : lth α ≤ lth ω₀ + 1) :
    ((gGePBWBasis N ψ).repr (gGeShiftedOp N ψ m hmN k • gGePBWBasis N ψ α)) ω₀ =
      ∑ r ∈ modeSetAt α d_min,
        if α - Finsupp.single ⟨d_min, r⟩ 1 = ω₀ then
          (α ⟨d_min, r⟩ : ℂ) * ((d_min.1 - m : ℤ) : ℂ) *
            gGeModeFun N ψ (m + d_min.1) (by omega) (LaurentPolynomial.T (k + r))
        else 0 := by
  let w := α.toMultiset.sort (· ≤ ·)
  have hw_pair : w.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ (· ≤ ·)
  have hw_len : w.length = lth α := by
    simp only [w, Multiset.length_sort, Finsupp.card_toMultiset_eq_degree, lth_def]
  have hw_nonneg : ∀ x ∈ w, 0 ≤ x.deg.1 :=
    fun x hx ↦ le_trans hd_min (hmin x (mem_supp_of_mem_sort hx))
  rw [gGeShiftedOp_def, shifted_smul_gGePBWBasis_eq_sum ψ hmN k α, map_sum, finsupp_sum_apply_elem]
  have hterm_j : ∀ j : Fin w.length,
      ((gGePBWBasis N ψ).repr
        (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) •
          (UniversalEnvelopingAlgebra.ι ℂ
              ⁅D m (by omega) k, (gLtBasis N (w.get j) : LoopWitt)⁆ •
            (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)) •
              whittakerGen (gGe N) ψ)))) ω₀ =
      if (w.get j).deg = d_min then
        if α - Finsupp.single ⟨d_min, (w.get j).mode⟩ 1 = ω₀ then
          ((d_min.1 - m : ℤ) : ℂ) *
            gGeModeFun N ψ (m + d_min.1) (by omega) (LaurentPolynomial.T (k + (w.get j).mode))
        else 0
      else 0 := by
    intro j; have hy_ge : d_min.1 ≤ (w.get j).deg.1 :=
      hmin (w.get j) (mem_supp_of_mem_sort (List.get_mem w j))
    have hdrop_nonneg : ∀ z ∈ w.drop (j + 1), 0 ≤ z.deg.1 :=
      fun z hz ↦ hw_nonneg z (List.mem_of_mem_drop hz)
    by_cases hy_eq_d : (w.get j).deg = d_min
    · have hy_val : (w.get j).deg.1 = d_min.1 := congrArg Subtype.val hy_eq_d
      have hy_mode_eq : w.get j = ⟨d_min, (w.get j).mode⟩ := PBWMode.ext hy_eq_d rfl
      simp only [hy_eq_d, ↓reduceIte]
      rw [lie_D_gLtBasis_split_coord hN ψ hmN k α ω₀ w rfl j (by omega) ?_]
      · have hfun_eq : gGeModeFun N ψ (m + (w.get j).deg.1) (by omega)
            (LaurentPolynomial.T (k + (w.get j).mode)) = gGeModeFun N ψ (m + d_min.1) (by omega)
            (LaurentPolynomial.T (k + (w.get j).mode)) := by congr 2; omega
        rw [← hy_mode_eq, hfun_eq, hy_val]
      · refine take_shifted_drop_coord_eq_zero ψ (by omega) (k + (w.get j).mode) w hw_pair j
          (((w.get j).deg.1 - m : ℤ) : ℂ) ω₀ (fun γ ↦ lth γ + 2 ≤ lth α) ?_ (by omega)
        refine Submodule.span_mono ?_ (gGeShiftedOp_smul_pbwMonomial_mem_strictSublist ψ
          (by omega : (N : ℤ) ≤ m + (w.get j).deg.1) (k + (w.get j).mode)
          (w.drop (j + 1)) hdrop_nonneg)
        rintro _ ⟨u', hu', hu'_len, rfl⟩; refine ⟨u', hu', ?_, rfl⟩
        rw [lth_toFinsupp_coe, List.length_append, List.length_take_of_le (Nat.le_of_lt j.2),
          ← hw_len]
        have hdrop_l : (w.drop (j + 1)).length = w.length - (j.1 + 1) := List.length_drop
        have hj_lt : j.1 < w.length := j.2; omega
    · have hy_gt : 2 * (N : ℤ) + 1 ≤ m + (w.get j).deg.1 := by
        have : (w.get j).deg.1 ≠ d_min.1 := fun h ↦ hy_eq_d (Subtype.ext h); omega
      simp only [hy_eq_d, ↓reduceIte]
      rw [lie_D_gLtBasis m (by omega) k (w.get j),
        map_smul (UniversalEnvelopingAlgebra.ι ℂ),
        smul_assoc, smul_comm (pbwMonomial _ _ _ (w.take j)),
        ι_D_smul_pbwMonomial_eq_zero_of_ge_two_mul_add_one hN ψ hy_gt (k + (w.get j).mode)
          (w.drop (j + 1)) hdrop_nonneg]
      simp only [smul_zero, map_zero, Finsupp.zero_apply]
  have hrhs_pull :
      (∑ r ∈ modeSetAt α d_min, if α - Finsupp.single ⟨d_min, r⟩ 1 = ω₀ then
        (α ⟨d_min, r⟩ : ℂ) * ((d_min.1 - m : ℤ) : ℂ) *
          gGeModeFun N ψ (m + d_min.1) (by omega) (LaurentPolynomial.T (k + r)) else 0) =
      ∑ r ∈ modeSetAt α d_min, (α ⟨d_min, r⟩ : ℂ) * (if α - Finsupp.single ⟨d_min, r⟩ 1 = ω₀ then
        ((d_min.1 - m : ℤ) : ℂ) *
          gGeModeFun N ψ (m + d_min.1) (by omega) (LaurentPolynomial.T (k + r)) else 0) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm_j j), hrhs_pull, ← sum_fin_modeAt_eq]

private lemma lthAt_toFinsupp_coe_of_forall_deg_eq {N : ℕ} (d : LtDeg N)
    (l : List (PBWMode (LtDeg N))) (hzd : ∀ z ∈ l, z.deg = d) :
    lthAt (Multiset.toFinsupp (l : Multiset (PBWMode (LtDeg N)))) d = l.length := by
  induction l with
  | nil => simp
  | cons z zs ihz =>
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton,
      lthAt_add, lthAt_single]
    simp only [hzd z (List.mem_cons_self ..), ↓reduceIte,
      ihz (fun q hq ↦ hzd q (List.mem_cons_of_mem z hq)), List.length_cons]; omega

private lemma shifted_smul_gGePBWBasis_coord_two_step {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ)
    (d_min : LtDeg N) (hd_min : 0 ≤ d_min.1)
    (hm_eq : m + d_min.1 = 2 * (N : ℤ) - 1)
    {α : PBWMode (LtDeg N) →₀ ℕ} (hmin : ∀ p ∈ α.support, d_min.1 ≤ p.deg.1)
    {ι : ℕ} (hι_pos : 1 ≤ ι) (hα_ι_le : lthAt α d_min ≤ ι)
    {α₁ v_plus : PBWMode (LtDeg N) →₀ ℕ}
    (hv_plus_len : lth α₁ = lth v_plus + 1)
    (hv_plus_ι : lthAt v_plus d_min = ι - 1)
    (hmax_ι : lthAt α d_min = ι → lth α ≤ lth α₁) :
    ((gGePBWBasis N ψ).repr (gGeShiftedOp N ψ m hmN k • gGePBWBasis N ψ α)) v_plus =
      (∑ r ∈ modeSetAt α d_min,
        if α - Finsupp.single ⟨d_min, r⟩ 1 = v_plus then
          (α ⟨d_min, r⟩ : ℂ) * ((d_min.1 - m : ℤ) : ℂ) *
            gGeModeFun N ψ (2 * (N : ℤ) - 1) (by omega) (LaurentPolynomial.T (k + r))
        else 0) +
      (∑ p ∈ α.support,
        if p.deg.1 = d_min.1 + 1 ∧ α - Finsupp.single p 1 = v_plus then
          (α p : ℂ) * ((p.deg.1 - m : ℤ) : ℂ) *
            gGeModeFun N ψ (2 * (N : ℤ)) (by omega) (LaurentPolynomial.T (k + p.mode))
        else 0) := by
  let w := α.toMultiset.sort (· ≤ ·)
  have hw_pair : w.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ (· ≤ ·)
  have hw_len : w.length = lth α := by
    simp only [w, Multiset.length_sort, Finsupp.card_toMultiset_eq_degree, lth_def]
  have hw_nonneg : ∀ x ∈ w, 0 ≤ x.deg.1 :=
    fun x hx ↦ le_trans hd_min (hmin x (mem_supp_of_mem_sort hx))
  rw [gGeShiftedOp_def, shifted_smul_gGePBWBasis_eq_sum ψ hmN k α, map_sum, finsupp_sum_apply_elem]
  have hterm_j : ∀ j : Fin w.length,
      ((gGePBWBasis N ψ).repr
        (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.take j) •
          (UniversalEnvelopingAlgebra.ι ℂ
              ⁅D m (by omega) k, (gLtBasis N (w.get j) : LoopWitt)⁆ •
            (pbwMonomial ℂ LoopWitt (fun i ↦ (gLtBasis N i : LoopWitt)) (w.drop (j + 1)) •
              whittakerGen (gGe N) ψ)))) v_plus =
      (if (w.get j).deg = d_min then
        if α - Finsupp.single ⟨d_min, (w.get j).mode⟩ 1 = v_plus then
          ((d_min.1 - m : ℤ) : ℂ) *
            gGeModeFun N ψ (2 * (N : ℤ) - 1) (by omega) (LaurentPolynomial.T (k + (w.get j).mode))
        else 0
      else 0) +
      (if (w.get j).deg.1 = d_min.1 + 1 ∧ α - Finsupp.single (w.get j) 1 = v_plus then
        (((w.get j).deg.1 - m : ℤ) : ℂ) *
          gGeModeFun N ψ (2 * (N : ℤ)) (by omega) (LaurentPolynomial.T (k + (w.get j).mode))
      else 0) := by
    intro j; have hy_ge : d_min.1 ≤ (w.get j).deg.1 :=
      hmin (w.get j) (mem_supp_of_mem_sort (List.get_mem w j))
    have hy_ltN : ((w.get j).deg : ℤ) < (N : ℤ) := (w.get j).deg.2.2
    have hdrop_nonneg : ∀ z ∈ w.drop (j + 1), 0 ≤ z.deg.1 :=
      fun z hz ↦ hw_nonneg z (List.mem_of_mem_drop hz)
    by_cases hy_deg0 : (w.get j).deg = d_min
    · have hy_val : (w.get j).deg.1 = d_min.1 := congrArg Subtype.val hy_deg0
      have hy_mode_eq : w.get j = ⟨d_min, (w.get j).mode⟩ := PBWMode.ext hy_deg0 rfl
      simp only [hy_deg0, ↓reduceIte]
      have hne1 : ¬ ((d_min : ℤ) = (d_min : ℤ) + 1 ∧ α - Finsupp.single (w.get j) 1 = v_plus) :=
        fun h ↦ by omega
      simp only [hne1, ↓reduceIte, add_zero]
      rw [lie_D_gLtBasis_split_coord hN ψ hmN k α v_plus w rfl j (by omega) ?_]
      · have hfun_eq : gGeModeFun N ψ (m + (w.get j).deg.1) (by omega)
            (LaurentPolynomial.T (k + (w.get j).mode)) = gGeModeFun N ψ (2 * (N : ℤ) - 1)
            (by omega) (LaurentPolynomial.T (k + (w.get j).mode)) := by congr 2; omega
        rw [← hy_mode_eq, hfun_eq, hy_val]
      · refine take_shifted_drop_coord_eq_zero ψ (by omega) (k + (w.get j).mode) w hw_pair j
          (((w.get j).deg.1 - m : ℤ) : ℂ) v_plus (fun γ ↦ lthAt γ d_min + 2 ≤ lthAt α d_min) ?_
          (by omega)
        have hdrop_all_dmin : ∀ z ∈ w.drop (j + 1), z.deg = d_min := by
          intro z hz; have hz_ge := hmin z (mem_supp_of_mem_sort (List.mem_of_mem_drop hz))
          have hyz : w.get j ≤ z := by
            have hw_split : w = w.take j ++ (w.get j :: w.drop (j + 1)) := by simp [w]
            exact (List.pairwise_cons.mp (hw_pair.sublist (by
              conv_rhs => rw [hw_split]
              exact List.Sublist.append (List.nil_sublist _) (List.Sublist.refl _)))).1 z hz
          have hz_le : z.deg.1 ≤ (w.get j).deg.1 := by
            rcases hyz with hlt | ⟨heq, _⟩
            · exact le_of_lt hlt
            · exact le_of_eq (congrArg Subtype.val heq.symm)
          exact Subtype.ext (by omega)
        refine Submodule.span_mono ?_ (gGeShiftedOp_smul_pbwMonomial_mem_strictSublist ψ
          (by omega : (N : ℤ) ≤ m + (w.get j).deg.1) (k + (w.get j).mode)
          (w.drop (j + 1)) hdrop_nonneg)
        rintro _ ⟨u', hu', hu'_len, rfl⟩; refine ⟨u', hu', ?_, rfl⟩
        have hα_cnt : lthAt α d_min =
            lthAt (Multiset.toFinsupp ((w.take j : List (PBWMode (LtDeg N))) :
              Multiset (PBWMode (LtDeg N)))) d_min + 1 + (w.drop (j + 1)).length := by
          have hα_eq : α = Multiset.toFinsupp ((w.take j : List (PBWMode (LtDeg N))) :
                Multiset (PBWMode (LtDeg N))) +
              (Finsupp.single (w.get j) 1 +
                Multiset.toFinsupp ((w.drop (j + 1) : List (PBWMode (LtDeg N))) :
                  Multiset (PBWMode (LtDeg N)))) := toFinsupp_sort_split α j
          rw [hα_eq, lthAt_add, lthAt_add, lthAt_single,
            ite_eq_left_iff.mpr (fun h ↦ absurd hy_deg0 h),
            lthAt_toFinsupp_coe_of_forall_deg_eq d_min _ hdrop_all_dmin]; omega
        rw [← Multiset.coe_add, map_add, lthAt_add,
          lthAt_toFinsupp_coe_of_forall_deg_eq d_min u'
            (fun z hz ↦ hdrop_all_dmin z (hu'.mem hz))]; omega
    · by_cases hy_deg1 : (w.get j).deg.1 = d_min.1 + 1
      · simp only [hy_deg0, hy_deg1, ↓reduceIte, true_and, zero_add]
        let dZero : LtDeg N := ⟨0, by omega, by omega⟩
        rw [lie_D_gLtBasis_split_coord hN ψ hmN k α v_plus w rfl j (by omega) ?_]
        · have hfun_eq : gGeModeFun N ψ (m + (w.get j).deg.1) (by omega)
              (LaurentPolynomial.T (k + (w.get j).mode)) = gGeModeFun N ψ (2 * (N : ℤ))
              (by omega) (LaurentPolynomial.T (k + (w.get j).mode)) := by congr 2; omega
          rw [hfun_eq, hy_deg1]
        · refine take_shifted_drop_coord_eq_zero ψ (by omega) (k + (w.get j).mode) w hw_pair j
            (((w.get j).deg.1 - m : ℤ) : ℂ) v_plus
            (fun γ ↦ lth γ + 2 ≤ lth α ∧ lthAt γ dZero < lthAt α dZero) ?_ ?_
          · refine Submodule.span_mono ?_ (gGeShiftedOp_smul_pbwMonomial_ge_two_mul hN ψ
              (by omega : 2 * (N : ℤ) ≤ m + (w.get j).deg.1) (k + (w.get j).mode)
              (w.drop (j + 1)) hdrop_nonneg)
            rintro _ ⟨u', hu', hu'_len, hu'_d0, rfl⟩; refine ⟨u', hu', ⟨?_, ?_⟩, rfl⟩
            · rw [lth_toFinsupp_coe, List.length_append,
                List.length_take_of_le (Nat.le_of_lt j.2), ← hw_len]
              have hdrop_l : (w.drop (j + 1)).length = w.length - (j.1 + 1) := List.length_drop
              have hj_lt : j.1 < w.length := j.2; omega
            · have hα_eq : α = Multiset.toFinsupp ((w.take j : List (PBWMode (LtDeg N))) :
                    Multiset (PBWMode (LtDeg N))) +
                  (Finsupp.single (w.get j) 1 +
                    Multiset.toFinsupp ((w.drop (j + 1) : List (PBWMode (LtDeg N))) :
                      Multiset (PBWMode (LtDeg N)))) := toFinsupp_sort_split α j
              have hdZero_eq : (⟨0, by omega, by omega⟩ : LtDeg N) = dZero := rfl
              rw [hdZero_eq] at hu'_d0; rw [← Multiset.coe_add, map_add, lthAt_add]
              conv_rhs => rw [hα_eq, lthAt_add, lthAt_add]
              omega
          · rintro ⟨hv_len, hv_d0⟩; by_cases hd0 : d_min = dZero
            · rw [hd0] at hv_plus_ι hα_ι_le; have hα_ι' : lthAt α dZero = ι := by omega
              have := hmax_ι (hd0 ▸ hα_ι'); omega
            · have hd_pos : 1 ≤ d_min.1 := by
                have : d_min.1 ≠ 0 := fun h ↦ hd0 (Subtype.ext h); omega
              have hα_d0 : lthAt α dZero = 0 := by
                simp only [lthAt_def, Finsupp.sum]; refine Finset.sum_eq_zero fun p hp ↦ ?_
                have hp_ge := hmin p hp; have hp_ne : p.deg ≠ dZero := fun h ↦ by
                  have : p.deg.1 = 0 := congrArg Subtype.val h; omega
                simp [hp_ne]
              omega
      · have hy_ge2 : 2 * (N : ℤ) + 1 ≤ m + (w.get j).deg.1 := by
          have : (w.get j).deg.1 ≠ d_min.1 := fun h ↦ hy_deg0 (Subtype.ext h); omega
        simp only [hy_deg0, hy_deg1, false_and, ↓reduceIte, add_zero]
        rw [lie_D_gLtBasis m (by omega) k (w.get j),
          map_smul (UniversalEnvelopingAlgebra.ι ℂ),
          smul_assoc, smul_comm (pbwMonomial _ _ _ (w.take j)),
          ι_D_smul_pbwMonomial_eq_zero_of_ge_two_mul_add_one hN ψ hy_ge2 (k + (w.get j).mode)
            (w.drop (j + 1)) hdrop_nonneg]
        simp only [smul_zero, map_zero, Finsupp.zero_apply]
  have hrhs₁ :
      (∑ r ∈ modeSetAt α d_min, if α - Finsupp.single ⟨d_min, r⟩ 1 = v_plus then
        (α ⟨d_min, r⟩ : ℂ) * ((d_min.1 - m : ℤ) : ℂ) *
          gGeModeFun N ψ (2 * (N : ℤ) - 1) (by omega) (LaurentPolynomial.T (k + r)) else 0) =
      ∑ r ∈ modeSetAt α d_min, (α ⟨d_min, r⟩ : ℂ) *
        (if α - Finsupp.single ⟨d_min, r⟩ 1 = v_plus then ((d_min.1 - m : ℤ) : ℂ) *
          gGeModeFun N ψ (2 * (N : ℤ) - 1) (by omega) (LaurentPolynomial.T (k + r)) else 0) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring
  have hrhs₂ :
      (∑ p ∈ α.support, if p.deg.1 = d_min.1 + 1 ∧ α - Finsupp.single p 1 = v_plus then
        (α p : ℂ) * ((p.deg.1 - m : ℤ) : ℂ) *
          gGeModeFun N ψ (2 * (N : ℤ)) (by omega) (LaurentPolynomial.T (k + p.mode)) else 0) =
      ∑ p ∈ α.support, (α p : ℂ) *
        (if p.deg.1 = d_min.1 + 1 ∧ α - Finsupp.single p 1 = v_plus then ((p.deg.1 - m : ℤ) : ℂ) *
          gGeModeFun N ψ (2 * (N : ℤ)) (by omega) (LaurentPolynomial.T (k + p.mode)) else 0) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ ↦ hterm_j j), Finset.sum_add_distrib, hrhs₁, hrhs₂,
    ← sum_fin_modeAt_eq, ← sum_fin_support_eq]

/-! ### 4. Proposition 3.8 and Proposition 3.9 -/

private lemma exists_nonscalar_whittaker_supp_props {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) {v : UniversalWhittakerModule (gGe N) ψ}
    (hv : v ∈ whittakerSpace (gGe N) ψ (UniversalWhittakerModule (gGe N) ψ))
    (hv_not_span : v ∉ Submodule.span ℂ ({whittakerGen (gGe N) ψ} :
      Set (UniversalWhittakerModule (gGe N) ψ))) :
    ∃ v₀ ∈ whittakerSpace (gGe N) ψ (UniversalWhittakerModule (gGe N) ψ),
      ((gGePBWBasis N ψ).repr v₀).support.Nonempty ∧
      (∀ α ∈ ((gGePBWBasis N ψ).repr v₀).support,
        α ≠ 0 ∧ lthAt α ⟨-1, by omega, by omega⟩ = 0 ∧ (degSet α).Nonempty ∧
        ∀ p ∈ α.support, 0 ≤ p.deg.1 ∧ p.deg.1 ≤ (N : ℤ) - 1) := by
  let c₀ := (gGePBWBasis N ψ).repr v 0; let v₀ := v - c₀ • whittakerGen (gGe N) ψ
  have hv₀_whit : v₀ ∈ whittakerSpace (gGe N) ψ (UniversalWhittakerModule (gGe N) ψ) :=
    Submodule.sub_mem _ hv (Submodule.smul_mem _ _ (whittakerGen_mem_whittakerSpace (gGe N) ψ))
  have hv₀_not_span : v₀ ∉ Submodule.span ℂ ({whittakerGen (gGe N) ψ} :
      Set (UniversalWhittakerModule (gGe N) ψ)) := by
    intro hmem; have heq : v = v₀ + c₀ • whittakerGen (gGe N) ψ := (sub_add_cancel v _).symm
    exact hv_not_span (heq ▸ Submodule.add_mem _ hmem
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ hv₀_not_span (h ▸ Submodule.zero_mem _)
  have hzero_not_mem : (0 : PBWMode (LtDeg N) →₀ ℕ) ∉ ((gGePBWBasis N ψ).repr v₀).support := by
    rw [Finsupp.notMem_support_iff]; dsimp only [v₀, c₀]
    rw [map_sub, LinearEquiv.map_smul, ← gGePBWBasis_zero N ψ, (gGePBWBasis N ψ).repr_self]; simp
  refine ⟨v₀, hv₀_whit, repr_support_nonempty_of_ne_zero hv₀_ne, fun α hα ↦ ?_⟩
  have hα_ne : α ≠ 0 := fun h ↦ hzero_not_mem (h ▸ hα)
  have hneg1 : lthAt α ⟨-1, by omega, by omega⟩ = 0 :=
    lthAt_negOne_eq_zero_of_mem_whittakerSpace hN ψ hv₀_whit hα
  have hp_bounds : ∀ p ∈ α.support, 0 ≤ p.deg.1 ∧ p.deg.1 ≤ (N : ℤ) - 1 := by
    intro p hp; have hltN := p.deg.2.2; have hge1 := p.deg.2.1
    have hne1 : p.deg.1 ≠ -1 := fun h ↦ by
      have hdeg_eq : p.deg = ⟨-1, by omega, by omega⟩ := Subtype.ext h
      have hpos : 0 < lthAt α ⟨-1, by omega, by omega⟩ := by
        simp only [lthAt_def, Finsupp.sum]; exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨p, hp, by simp [hdeg_eq, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)]⟩
      omega
    omega
  obtain ⟨p₀, hp₀⟩ := Finsupp.support_nonempty_iff.mpr hα_ne
  exact ⟨hα_ne, hneg1, ⟨p₀.deg, mem_degSet_iff.mpr ⟨p₀.mode, hp₀⟩⟩, hp_bounds⟩

private lemma laurent_sum_modeAt_ne_zero {N : ℕ}
    (S : Finset (PBWMode (LtDeg N) →₀ ℕ))
    {α₁ : PBWMode (LtDeg N) →₀ ℕ} (hα₁ : α₁ ∈ S)
    (d_min : LtDeg N) {k_s : ℤ} (hks_mem : k_s ∈ modeSetAt α₁ d_min)
    (c : (PBWMode (LtDeg N) →₀ ℕ) → ℤ → ℂ) (hc : c α₁ k_s ≠ 0) :
    (∑ α ∈ S, ∑ r ∈ modeSetAt α d_min,
      if α - Finsupp.single ⟨d_min, r⟩ 1 = α₁ - Finsupp.single ⟨d_min, k_s⟩ 1 then
        c α r • (LaurentPolynomial.T r : ℂ[T;T⁻¹]) else 0) ≠ 0 := by
  have hks_pos₁ : 1 ≤ α₁ ⟨d_min, k_s⟩ :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (modeSetAt_mem_support hks_mem))
  intro hf0; have hcoeff := congrArg (fun g : ℂ[T;T⁻¹] ↦ g.coeff k_s) hf0
  simp only [laurent_finset_sum_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  have hterm_ks : ∀ α ∈ S, (∑ r ∈ modeSetAt α d_min,
      (if α - Finsupp.single ⟨d_min, r⟩ 1 = α₁ - Finsupp.single ⟨d_min, k_s⟩ 1 then
        c α r • (LaurentPolynomial.T r : ℂ[T;T⁻¹]) else 0).coeff k_s) =
      if α = α₁ then c α₁ k_s else 0 := by
    intro α _; by_cases hks_α : k_s ∈ modeSetAt α d_min
    · rw [Finset.sum_eq_single k_s]
      · have hr_pos : 1 ≤ α ⟨d_min, k_s⟩ :=
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (modeSetAt_mem_support hks_α))
        have hα_iff :
            (α - Finsupp.single ⟨d_min, k_s⟩ 1 = α₁ - Finsupp.single ⟨d_min, k_s⟩ 1) ↔
              α = α₁ := by
          refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
          have h1 := congrArg (· + Finsupp.single ⟨d_min, k_s⟩ 1) heq
          rwa [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hr_pos),
            tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hks_pos₁)] at h1
        simp only [hα_iff]; split_ifs with hα_eq
        · subst α; change (c α₁ k_s • (LaurentPolynomial.T k_s : ℂ[T;T⁻¹]).coeff) k_s = _
          simp [Finsupp.smul_apply, LaurentPolynomial.T_apply]
        · rfl
      · intro r _ hr_ne; split_ifs
        · change (c α r • (LaurentPolynomial.T r : ℂ[T;T⁻¹]).coeff) k_s = 0
          simp [Finsupp.smul_apply, LaurentPolynomial.T_apply, hr_ne]
        · rfl
      · exact fun hnot ↦ absurd hks_α hnot
    · have hα_ne : α ≠ α₁ := fun h ↦ hks_α (h ▸ hks_mem)
      simp only [hα_ne, ↓reduceIte]; refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_ne : r ≠ k_s := fun h ↦ hks_α (h ▸ hr); split_ifs
      · change (c α r • (LaurentPolynomial.T r : ℂ[T;T⁻¹]).coeff) k_s = 0
        simp [Finsupp.smul_apply, LaurentPolynomial.T_apply, hr_ne]
      · rfl
  rw [Finset.sum_congr rfl hterm_ks, Finset.sum_ite_eq' S α₁] at hcoeff
  simp only [hα₁, ↓reduceIte] at hcoeff; exact hc hcoeff

private lemma laurentAct_modeAt_sum_apply {N : ℕ}
    (S : Finset (PBWMode (LtDeg N) →₀ ℕ)) (d_min : LtDeg N)
    (v_plus : PBWMode (LtDeg N) →₀ ℕ) (c : (PBWMode (LtDeg N) →₀ ℕ) → ℤ → ℂ)
    (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (k : ℤ) :
    laurentAct (∑ α ∈ S, ∑ r ∈ modeSetAt α d_min,
      if α - Finsupp.single ⟨d_min, r⟩ 1 = v_plus then
        c α r • (LaurentPolynomial.T r : ℂ[T;T⁻¹]) else 0) φ (LaurentPolynomial.T k) =
    ∑ α ∈ S, ∑ r ∈ modeSetAt α d_min, if α - Finsupp.single ⟨d_min, r⟩ 1 = v_plus then
      c α r * φ (LaurentPolynomial.T (k + r)) else 0 := by
  simp only [laurentAct_apply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs
  · rw [Algebra.smul_mul_assoc, map_smul, ← LaurentPolynomial.T_add, add_comm r k, smul_eq_mul]
  · simp

private lemma exists_min_deg_in_support {N : ℕ}
    (suppV : Finset (PBWMode (LtDeg N) →₀ ℕ)) (hsupp_ne : suppV.Nonempty)
    (hsupp_props : ∀ α ∈ suppV,
      α ≠ 0 ∧ lthAt α ⟨-1, by omega, by omega⟩ = 0 ∧ (degSet α).Nonempty ∧
      ∀ p ∈ α.support, 0 ≤ p.deg.1 ∧ p.deg.1 ≤ (N : ℤ) - 1) :
    ∃ d_min : LtDeg N, 0 ≤ d_min.1 ∧ d_min.1 ≤ (N : ℤ) - 1 ∧
      (∀ α ∈ suppV, ∀ p ∈ α.support, d_min.1 ≤ p.deg.1) ∧
      (suppV.filter (fun α ↦ d_min ∈ degSet α)).Nonempty := by
  let D_all : Finset (LtDeg N) := suppV.biUnion degSet
  have hD_all : D_all.Nonempty := by
    obtain ⟨α, hα⟩ := hsupp_ne; obtain ⟨d, hd⟩ := (hsupp_props α hα).2.2.1
    exact ⟨d, Finset.mem_biUnion.mpr ⟨α, hα, hd⟩⟩
  let d_min : LtDeg N := D_all.min' hD_all
  obtain ⟨α₀, hα₀, hd₀⟩ := Finset.mem_biUnion.mp (Finset.min'_mem D_all hD_all)
  obtain ⟨r₀, hr₀⟩ := mem_degSet_iff.mp hd₀
  refine ⟨d_min, ((hsupp_props α₀ hα₀).2.2.2 ⟨d_min, r₀⟩ hr₀).1,
    ((hsupp_props α₀ hα₀).2.2.2 ⟨d_min, r₀⟩ hr₀).2, ?_, ⟨α₀, Finset.mem_filter.mpr ⟨hα₀, hd₀⟩⟩⟩
  intro α hα p hp; exact Finset.min'_le D_all p.deg
    (Finset.mem_biUnion.mpr ⟨α, hα, mem_degSet_iff.mpr ⟨p.mode, hp⟩⟩)

private lemma exists_min_modeAt_sub_len {N : ℕ}
    (α₁ : PBWMode (LtDeg N) →₀ ℕ) (d_min : LtDeg N) (hdeg : d_min ∈ degSet α₁) :
    ∃ k_s : ℤ, k_s ∈ modeSetAt α₁ d_min ∧
      lth α₁ = lth (α₁ - Finsupp.single ⟨d_min, k_s⟩ 1) + 1 := by
  have hmode₁_ne : (modeSetAt α₁ d_min).Nonempty := by
    obtain ⟨r, hr⟩ := mem_degSet_iff.mp hdeg
    simp only [modeSetAt_def, Finset.Nonempty, Finset.mem_image, Finset.mem_filter]
    exact ⟨r, ⟨d_min, r⟩, ⟨hr, rfl⟩, rfl⟩
  let k_s : ℤ := (modeSetAt α₁ d_min).min' hmode₁_ne
  have hks_mem : k_s ∈ modeSetAt α₁ d_min := Finset.min'_mem _ hmode₁_ne
  have h1 : Finsupp.single ⟨d_min, k_s⟩ 1 ≤ α₁ := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (modeSetAt_mem_support hks_mem)))
  exact ⟨k_s, hks_mem,
    by simpa [lth_add, lth_single] using (congrArg lth (tsub_add_cancel_of_le h1)).symm⟩

private lemma whittakerSpace_shifted_coord_sum_eq_zero {N : ℕ}
    (ψ : WhittakerFunction (gGe N)) {m : ℤ} (hmN : (N : ℤ) ≤ m) (k : ℤ)
    {v₀ : UniversalWhittakerModule (gGe N) ψ}
    (hv₀ : v₀ ∈ whittakerSpace (gGe N) ψ (UniversalWhittakerModule (gGe N) ψ))
    (target : PBWMode (LtDeg N) →₀ ℕ) :
    ∑ α ∈ ((gGePBWBasis N ψ).repr v₀).support,
      ((gGePBWBasis N ψ).repr
        (gGeShiftedOp N ψ m hmN k •
          (((gGePBWBasis N ψ).repr v₀ α) • gGePBWBasis N ψ α))) target = 0 := by
  have hcoord := congrArg (fun u ↦ (gGePBWBasis N ψ).repr u target)
    (gGeShiftedOp_smul_eq_zero_of_mem_whittakerSpace ψ hmN k hv₀)
  conv_lhs at hcoord => rw [basis_repr_expansion ψ v₀]
  rwa [Finset.smul_sum, map_sum, finsupp_sum_apply_elem, map_zero, Finsupp.zero_apply] at hcoord

/-- **Proposition 3.8**: if $\psi_{2N} \notin \mathcal{E}$, then
$W(\mathfrak{g}_{\ge N}, \psi)_\psi \le \mathbb{C} v_\psi$. -/
theorem whittakerSpace_le_span_of_two_mul_not_mem {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N))
    (h2N : gGeModeFun N ψ (2 * (N : ℤ)) (by omega) ∉ expPolySubmodule) :
    whittakerSpace (gGe N) ψ (UniversalWhittakerModule (gGe N) ψ) ≤
      Submodule.span ℂ ({whittakerGen (gGe N) ψ} :
        Set (UniversalWhittakerModule (gGe N) ψ)) := by
  intro v hv; by_contra hv_not_span
  obtain ⟨v₀, hv₀_whit, hsupp_ne, hsupp_props⟩ :=
    exists_nonscalar_whittaker_supp_props hN ψ hv hv_not_span
  let suppV := ((gGePBWBasis N ψ).repr v₀).support
  obtain ⟨d_min, hd_min_lo, hd_min_hi, hall_ge_dmin, hS_ℓ⟩ :=
    exists_min_deg_in_support suppV hsupp_ne hsupp_props
  let S_ℓ := suppV.filter (fun α ↦ d_min ∈ degSet α)
  obtain ⟨α₁, hα₁_mem, hα₁_max⟩ := exists_pbwGt_max_of_nonempty hS_ℓ
  obtain ⟨hα₁_supp, hα₁_deg⟩ := Finset.mem_filter.mp hα₁_mem
  obtain ⟨k_s, hks_mem, hlth_ω₀⟩ := exists_min_modeAt_sub_len α₁ d_min hα₁_deg
  let ω₀ : PBWMode (LtDeg N) →₀ ℕ := α₁ - Finsupp.single ⟨d_min, k_s⟩ 1
  change lth α₁ = lth ω₀ + 1 at hlth_ω₀
  let m : ℤ := 2 * (N : ℤ) - d_min.1
  let coeffFn (α : PBWMode (LtDeg N) →₀ ℕ) (r : ℤ) : ℂ :=
    ((gGePBWBasis N ψ).repr v₀ α) * (α ⟨d_min, r⟩ : ℂ) * ((d_min.1 - m : ℤ) : ℂ)
  let f : ℂ[T;T⁻¹] := ∑ α ∈ S_ℓ, ∑ r ∈ modeSetAt α d_min,
    if α - Finsupp.single ⟨d_min, r⟩ 1 = ω₀ then
      coeffFn α r • (LaurentPolynomial.T r : ℂ[T;T⁻¹]) else 0
  have hf_ne : f ≠ 0 := by
    have hc1 : (gGePBWBasis N ψ).repr v₀ α₁ ≠ 0 := Finsupp.mem_support_iff.mp hα₁_supp
    have hks_ne0 : α₁ ⟨d_min, k_s⟩ ≠ 0 := Finsupp.mem_support_iff.mp (modeSetAt_mem_support hks_mem)
    have hc2 : ((α₁ ⟨d_min, k_s⟩ : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hks_ne0
    have hc3 : ((d_min.1 - m : ℤ) : ℂ) ≠ 0 := by
      dsimp only [m]; exact_mod_cast (by omega : d_min.1 - (2 * (N : ℤ) - d_min.1) ≠ 0)
    exact laurent_sum_modeAt_ne_zero S_ℓ hα₁_mem d_min hks_mem coeffFn
      (mul_ne_zero (mul_ne_zero hc1 hc2) hc3)
  have hf_ann : f ∈ laurentAnn (gGeModeFun N ψ (2 * (N : ℤ)) (by omega)) := by
    rw [mem_laurentAnn_iff]; refine laurent_dual_ext fun k ↦ ?_; rw [LinearMap.zero_apply]
    have hcoord := whittakerSpace_shifted_coord_sum_eq_zero ψ (m := m) (by omega) k hv₀_whit ω₀
    have hterm_supp : ∀ α ∈ suppV, ((gGePBWBasis N ψ).repr (gGeShiftedOp N ψ m (by omega) k •
          (((gGePBWBasis N ψ).repr v₀ α) • gGePBWBasis N ψ α))) ω₀ =
        if α ∈ S_ℓ then ∑ r ∈ modeSetAt α d_min,
          if α - Finsupp.single ⟨d_min, r⟩ 1 = ω₀ then
            coeffFn α r * gGeModeFun N ψ (2 * (N : ℤ)) (by omega) (LaurentPolynomial.T (k + r))
          else 0 else 0 := by
      intro α hα; rw [smul_comm, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases hα_S : α ∈ S_ℓ
      · simp only [hα_S, ↓reduceIte]
        have hlth_le : lth α ≤ lth α₁ := lth_le_of_pbwGt_max (hα₁_max α hα_S)
        rw [shifted_smul_gGePBWBasis_coord_at_min_deg hN ψ (by omega) k d_min hd_min_lo
          (hall_ge_dmin α hα) (by omega) (by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs
        · have hfun_eq : gGeModeFun N ψ (m + d_min.1) (by omega) (LaurentPolynomial.T (k + r)) =
              gGeModeFun N ψ (2 * (N : ℤ)) (by omega) (LaurentPolynomial.T (k + r)) := by
            congr 2; omega
          rw [hfun_eq]; dsimp only [coeffFn]; ring
        · simp
      · simp only [hα_S, ↓reduceIte]
        have hnot_deg : d_min ∉ degSet α := fun hd ↦ hα_S (Finset.mem_filter.mpr ⟨hα, hd⟩)
        have hmin_gt : ∀ p ∈ α.support, 2 * (N : ℤ) + 1 ≤ m + p.deg.1 := by
          intro p hp; have hp_ge := hall_ge_dmin α hα p hp
          have hp_ne : p.deg.1 ≠ d_min.1 := fun h ↦ hnot_deg (mem_degSet_iff.mpr ⟨p.mode,
            (PBWMode.ext (Subtype.ext h) rfl : p = ⟨d_min, p.mode⟩) ▸ hp⟩)
          omega
        rw [shifted_smul_gGePBWBasis_eq_zero_of_min_deg hN ψ (by omega) k
            (fun p hp ↦ le_trans hd_min_lo (hall_ge_dmin α hα p hp)) hmin_gt,
          map_zero, Finsupp.zero_apply, mul_zero]
    rw [Finset.sum_congr rfl hterm_supp, ← Finset.sum_filter] at hcoord
    have hfilter_eq : suppV.filter (fun α ↦ α ∈ S_ℓ) = S_ℓ := by ext α; simp [S_ℓ]
    rw [hfilter_eq] at hcoord; dsimp only [f]; rw [laurentAct_modeAt_sum_apply]; exact hcoord
  exact h2N ((laurentAnn_ne_bot_iff_mem_expPolySubmodule _).mp
    ((Submodule.ne_bot_iff _).mpr ⟨f, hf_ann, hf_ne⟩))

/-- **Proposition 3.8 (Equality form)**: if $\psi_{2N} \notin \mathcal{E}$, then
$W(\mathfrak{g}_{\ge N}, \psi)_\psi = \mathbb{C} v_\psi$. -/
theorem whittakerSpace_eq_span_of_two_mul_not_mem {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N))
    (h2N : gGeModeFun N ψ (2 * (N : ℤ)) (by omega) ∉ expPolySubmodule) :
    whittakerSpace (gGe N) ψ (UniversalWhittakerModule (gGe N) ψ) =
      Submodule.span ℂ ({whittakerGen (gGe N) ψ} :
        Set (UniversalWhittakerModule (gGe N) ψ)) :=
  le_antisymm (whittakerSpace_le_span_of_two_mul_not_mem hN ψ h2N)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (whittakerGen_mem_whittakerSpace _ _)))

/-- **Proposition 3.9**: if $\psi_{2N} \in \mathcal{E}$ and
$\psi_{2N-1} \notin \mathcal{E}$, then
$W(\mathfrak{g}_{\ge N}, \psi)_\psi \le \mathbb{C} v_\psi$. -/
theorem whittakerSpace_le_span_of_not_mem_two_mul_sub_one {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N))
    (h2N : gGeModeFun N ψ (2 * (N : ℤ)) (by omega) ∈ expPolySubmodule)
    (h2N1 : gGeModeFun N ψ (2 * (N : ℤ) - 1) (by omega) ∉ expPolySubmodule) :
    whittakerSpace (gGe N) ψ (UniversalWhittakerModule (gGe N) ψ) ≤
      Submodule.span ℂ ({whittakerGen (gGe N) ψ} :
        Set (UniversalWhittakerModule (gGe N) ψ)) := by
  intro v hv; by_contra hv_not_span
  obtain ⟨v₀, hv₀_whit, hsupp_ne, hsupp_props⟩ :=
    exists_nonscalar_whittaker_supp_props hN ψ hv hv_not_span
  let suppV := ((gGePBWBasis N ψ).repr v₀).support
  obtain ⟨d_min, hd_min_lo, hd_min_hi, hall_ge_dmin, hS_dmin⟩ :=
    exists_min_deg_in_support suppV hsupp_ne hsupp_props
  let ι : ℕ := suppV.sup (fun α ↦ lthAt α d_min)
  have hι_pos : 1 ≤ ι := by
    obtain ⟨α, hα_fl⟩ := hS_dmin; obtain ⟨hα, hd⟩ := Finset.mem_filter.mp hα_fl
    exact le_trans (lthAt_pos_iff_mem_degSet.mpr hd)
      (Finset.le_sup (f := fun β ↦ lthAt β d_min) hα)
  let S_ι := suppV.filter (fun α ↦ lthAt α d_min = ι)
  have hS_ι : S_ι.Nonempty := by
    obtain ⟨α, hα, hα_eq⟩ := Finset.exists_mem_eq_sup suppV hsupp_ne (fun α ↦ lthAt α d_min)
    exact ⟨α, Finset.mem_filter.mpr ⟨hα, hα_eq.symm⟩⟩
  obtain ⟨α₁, hα₁_mem, hα₁_max⟩ := exists_pbwGt_max_of_nonempty hS_ι
  obtain ⟨hα₁_supp, hα₁_ι⟩ := Finset.mem_filter.mp hα₁_mem
  obtain ⟨k_s, hks_mem, hlth_vplus⟩ :=
    exists_min_modeAt_sub_len α₁ d_min (lthAt_pos_iff_mem_degSet.mp (hα₁_ι.symm ▸ hι_pos))
  let v_plus : PBWMode (LtDeg N) →₀ ℕ := α₁ - Finsupp.single ⟨d_min, k_s⟩ 1
  change lth α₁ = lth v_plus + 1 at hlth_vplus
  have hlthAt_vplus : lthAt v_plus d_min = ι - 1 := by
    have hks_le : Finsupp.single ⟨d_min, k_s⟩ 1 ≤ α₁ := Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (modeSetAt_mem_support hks_mem)))
    have h2 := congrArg (fun u ↦ lthAt u d_min) (tsub_add_cancel_of_le hks_le)
    rw [lthAt_add, lthAt_single] at h2; simp only [↓reduceIte] at h2
    dsimp only [v_plus] at h2 ⊢; omega
  let m : ℤ := 2 * (N : ℤ) - 1 - d_min.1
  let c₁ (α : PBWMode (LtDeg N) →₀ ℕ) (r : ℤ) : ℂ :=
    ((gGePBWBasis N ψ).repr v₀ α) * (α ⟨d_min, r⟩ : ℂ) * ((d_min.1 - m : ℤ) : ℂ)
  let f₁ : ℂ[T;T⁻¹] := ∑ α ∈ suppV, ∑ r ∈ modeSetAt α d_min,
    if α - Finsupp.single ⟨d_min, r⟩ 1 = v_plus then
      c₁ α r • (LaurentPolynomial.T r : ℂ[T;T⁻¹]) else 0
  let f₂ : ℂ[T;T⁻¹] := ∑ α ∈ suppV, ∑ p ∈ α.support,
    if p.deg.1 = d_min.1 + 1 ∧ α - Finsupp.single p 1 = v_plus then
      (((gGePBWBasis N ψ).repr v₀ α) * (α p : ℂ) * ((p.deg.1 - m : ℤ) : ℂ)) •
        (LaurentPolynomial.T p.mode : ℂ[T;T⁻¹]) else 0
  have hf₁_ne : f₁ ≠ 0 := by
    have hc1 : (gGePBWBasis N ψ).repr v₀ α₁ ≠ 0 := Finsupp.mem_support_iff.mp hα₁_supp
    have hks_ne0 : α₁ ⟨d_min, k_s⟩ ≠ 0 := Finsupp.mem_support_iff.mp (modeSetAt_mem_support hks_mem)
    have hc2 : ((α₁ ⟨d_min, k_s⟩ : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hks_ne0
    have hc3 : ((d_min.1 - m : ℤ) : ℂ) ≠ 0 := by
      dsimp only [m]; exact_mod_cast (by omega : d_min.1 - (2 * (N : ℤ) - 1 - d_min.1) ≠ 0)
    exact laurent_sum_modeAt_ne_zero suppV hα₁_supp d_min hks_mem c₁
      (mul_ne_zero (mul_ne_zero hc1 hc2) hc3)
  have hact_eq : laurentAct f₁ (gGeModeFun N ψ (2 * (N : ℤ) - 1) (by omega)) +
      laurentAct f₂ (gGeModeFun N ψ (2 * (N : ℤ)) (by omega)) = 0 := by
    refine laurent_dual_ext fun k ↦ ?_; rw [LinearMap.add_apply, LinearMap.zero_apply]
    have hcoord := whittakerSpace_shifted_coord_sum_eq_zero ψ (m := m) (by omega) k hv₀_whit v_plus
    have hterm_α : ∀ α ∈ suppV, ((gGePBWBasis N ψ).repr (gGeShiftedOp N ψ m (by omega) k •
          (((gGePBWBasis N ψ).repr v₀ α) • gGePBWBasis N ψ α))) v_plus =
        (∑ r ∈ modeSetAt α d_min, if α - Finsupp.single ⟨d_min, r⟩ 1 = v_plus then
          c₁ α r * gGeModeFun N ψ (2 * (N : ℤ) - 1) (by omega) (LaurentPolynomial.T (k + r))
        else 0) + (∑ p ∈ α.support,
          if p.deg.1 = d_min.1 + 1 ∧ α - Finsupp.single p 1 = v_plus then
            (((gGePBWBasis N ψ).repr v₀ α) * (α p : ℂ) * ((p.deg.1 - m : ℤ) : ℂ)) *
              gGeModeFun N ψ (2 * (N : ℤ)) (by omega) (LaurentPolynomial.T (k + p.mode))
          else 0) := by
      intro α hα; rw [smul_comm, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
      have hmax_ι : lthAt α d_min = ι → lth α ≤ lth α₁ :=
        fun hι_eq ↦ lth_le_of_pbwGt_max (hα₁_max α (Finset.mem_filter.mpr ⟨hα, hι_eq⟩))
      rw [shifted_smul_gGePBWBasis_coord_two_step hN ψ (by omega) k d_min hd_min_lo
        (by omega) (hall_ge_dmin α hα) hι_pos (Finset.le_sup (f := fun β ↦ lthAt β d_min) hα)
        hlth_vplus hlthAt_vplus hmax_ι, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> [dsimp only [c₁]; skip] <;> ring
      · refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm_α, Finset.sum_add_distrib] at hcoord
    have hact_f₂ : laurentAct f₂ (gGeModeFun N ψ (2 * (N : ℤ)) (by omega)) (LaurentPolynomial.T k) =
        ∑ α ∈ suppV, ∑ p ∈ α.support,
          if p.deg.1 = d_min.1 + 1 ∧ α - Finsupp.single p 1 = v_plus then
            (((gGePBWBasis N ψ).repr v₀ α) * (α p : ℂ) * ((p.deg.1 - m : ℤ) : ℂ)) *
              gGeModeFun N ψ (2 * (N : ℤ)) (by omega) (LaurentPolynomial.T (k + p.mode))
          else 0 := by
      simp only [f₂, laurentAct_apply, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs
      · rw [Algebra.smul_mul_assoc, map_smul, ← LaurentPolynomial.T_add, add_comm p.mode k,
          smul_eq_mul]
      · simp
    dsimp only [f₁]; rw [laurentAct_modeAt_sum_apply, hact_f₂]; exact hcoord
  have hf₁_mem_E : laurentAct f₁ (gGeModeFun N ψ (2 * (N : ℤ) - 1) (by omega)) ∈
      expPolySubmodule := by
    rw [eq_neg_of_add_eq_zero_left hact_eq]
    exact Submodule.neg_mem _ (laurentAct_mem_expPolySubmodule f₂ h2N)
  exact hf₁_ne ((laurentAct_mem_expPolySubmodule_iff_eq_zero h2N1 f₁).mp hf₁_mem_E)

/-- **Proposition 3.9 (Equality form)**: if $\psi_{2N} \in \mathcal{E}$ and
$\psi_{2N-1} \notin \mathcal{E}$, then
$W(\mathfrak{g}_{\ge N}, \psi)_\psi = \mathbb{C} v_\psi$. -/
theorem whittakerSpace_eq_span_of_not_mem_two_mul_sub_one {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N))
    (h2N : gGeModeFun N ψ (2 * (N : ℤ)) (by omega) ∈ expPolySubmodule)
    (h2N1 : gGeModeFun N ψ (2 * (N : ℤ) - 1) (by omega) ∉ expPolySubmodule) :
    whittakerSpace (gGe N) ψ (UniversalWhittakerModule (gGe N) ψ) =
      Submodule.span ℂ ({whittakerGen (gGe N) ψ} :
        Set (UniversalWhittakerModule (gGe N) ψ)) :=
  le_antisymm (whittakerSpace_le_span_of_not_mem_two_mul_sub_one hN ψ h2N h2N1)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (whittakerGen_mem_whittakerSpace _ _)))

/-! ### 5. Theorem 3.3 -/

private lemma whittakerGen_gGe_ne_zero (N : ℕ) (ψ : WhittakerFunction (gGe N)) :
    whittakerGen (gGe N) ψ ≠ 0 := by
  intro h0; have h1 := congrArg (fun u ↦ (gGePBWBasis N ψ).repr u 0) h0
  rw [← gGePBWBasis_zero N ψ, (gGePBWBasis N ψ).repr_self] at h1; simp at h1

private lemma isWhittakerModule_gGe (N : ℕ) (ψ : WhittakerFunction (gGe N)) :
    IsWhittakerModule (gGe N) ψ (UniversalWhittakerModule (gGe N) ψ) :=
  ⟨whittakerGen (gGe N) ψ, whittakerGen_mem_whittakerSpace (gGe N) ψ,
    whittakerGen_gGe_ne_zero N ψ, lieSpan_whittakerGen_eq_top (gGe N) ψ⟩

private lemma aEnvelopingOrbit_le_of_lie_mem {N : ℕ} (ψ : WhittakerFunction (gGe N))
    (v : UniversalWhittakerModule (gGe N) ψ)
    (S : Submodule ℂ (UniversalWhittakerModule (gGe N) ψ)) (hvS : v ∈ S)
    (hlie : ∀ (x : gGe N) (u : UniversalWhittakerModule (gGe N) ψ),
      u ∈ S → ⁅(x : LoopWitt), u⁆ ∈ S) :
    aEnvelopingOrbit (gGe N) (UniversalWhittakerModule (gGe N) ψ) v ≤ S := by
  refine Submodule.span_le.mpr ?_; rintro _ ⟨u, rfl⟩; dsimp only
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
  | ι x => rw [map_ι, representation_ι_apply]; exact hlie x v hvS
  | algebraMap c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_one]; exact S.smul_mem c hvS
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, map_add, LinearMap.add_apply]; exact S.add_mem (ih₁ v hvS) (ih₂ v hvS)
  | mul u₁ u₂ ih₁ ih₂ => rw [map_mul, map_mul, mul_apply_eq_comp]; exact ih₁ _ (ih₂ v hvS)

private lemma mem_gGe_repr_support_ge {N : ℕ} (x : gGe N) {p : WittIndex × ℤ}
    (hp : p ∈ (loopWittBasis.repr (x : LoopWitt)).support) : (N : ℤ) ≤ p.1.1 := by
  by_contra hnot; push Not at hnot
  have hzero : ∀ y ∈ (gGe N : Submodule ℂ LoopWitt), (loopWittBasis.repr y) p = 0 := by
    intro y hy; induction hy using Submodule.span_induction with
    | mem _ hq =>
      rcases hq with ⟨m, hm, l, hmN, rfl⟩
      rw [(loopWittBasis_apply (⟨m, hm⟩, l)).symm, loopWittBasis.repr_self, Finsupp.single_apply]
      have hne : ((⟨m, hm⟩, l) : WittIndex × ℤ) ≠ p := fun h ↦ by
        have : m = p.1.1 := congrArg (fun q : WittIndex × ℤ ↦ q.1.1) h; omega
      simp [hne]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, Finsupp.coe_add, Pi.add_apply, ih₁, ih₂, add_zero]
    | smul c _ _ ih => rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, ih, smul_zero]
  exact Finsupp.mem_support_iff.mp hp (hzero (x : LoopWitt) x.property)

private lemma isNilpotent_of_locallyNilpotent_noetherian {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [IsNoetherian R M] (T : Module.End R M)
    (hloc : ∀ m : M, ∃ n : ℕ, (T ^ n) m = 0) : IsNilpotent T := by
  let kerPow : ℕ →o Submodule R M :=
    { toFun := fun k ↦ LinearMap.ker (T ^ k)
      monotone' := fun m n hmn w hw ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; rw [LinearMap.mem_ker] at hw ⊢
        rw [add_comm, pow_add, mul_apply_eq_comp, hw, map_zero] }
  obtain ⟨K, hK⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance kerPow
  refine ⟨K, LinearMap.ext fun u ↦ ?_⟩; obtain ⟨n, hn⟩ := hloc u
  have huK : u ∈ kerPow (K + n) := kerPow.monotone (Nat.le_add_left n K) hn
  rwa [← hK (K + n) (Nat.le_add_right K n)] at huK

private lemma exists_clean_supp_mem_lieSubmodule {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N))
    (M : LieSubmodule ℂ LoopWitt (UniversalWhittakerModule (gGe N) ψ)) (hM : M ≠ ⊥) :
    ∃ v ∈ M, v ≠ 0 ∧
      ∀ α ∈ ((gGePBWBasis N ψ).repr v).support, lthAt α ⟨-1, by omega, by omega⟩ = 0 := by
  let dNegOne : LtDeg N := ⟨-1, by omega, by omega⟩
  let maxLth (v : UniversalWhittakerModule (gGe N) ψ) : ℕ :=
    ((gGePBWBasis N ψ).repr v).support.sup lth
  let maxLthNegOne (v : UniversalWhittakerModule (gGe N) ψ) : ℕ :=
    (((gGePBWBasis N ψ).repr v).support.filter (fun α ↦ lth α = maxLth v)).sup
      (fun α ↦ lthAt α dNegOne)
  let rankVal (v : UniversalWhittakerModule (gGe N) ψ) : ℕ :=
    maxLth v * (maxLth v + 1) + maxLthNegOne v
  have hmax_neg_le : ∀ v : UniversalWhittakerModule (gGe N) ψ, maxLthNegOne v ≤ maxLth v :=
    fun v ↦ Finset.sup_le fun α hα ↦ (Finset.mem_filter.mp hα).2 ▸ lthAt_le_lth α dNegOne
  suffices hrec : ∀ (r : ℕ) (v : UniversalWhittakerModule (gGe N) ψ),
      v ∈ M → v ≠ 0 → rankVal v ≤ r →
      ∃ v' ∈ M, v' ≠ 0 ∧ ∀ α ∈ ((gGePBWBasis N ψ).repr v').support, lthAt α dNegOne = 0 by
    obtain ⟨v₀, hv₀M, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h ↦ hM (LieSubmodule.toSubmodule_injective h))
    exact hrec (rankVal v₀) v₀ hv₀M hv₀0 le_rfl
  intro r; induction r with
  | zero =>
    intro v hvM hv0 hr0; refine ⟨v, hvM, hv0, fun α hα ↦ ?_⟩
    have h1 := Finset.le_sup (f := lth) hα; have h2 := lthAt_le_lth α dNegOne
    have h3 : maxLth v = 0 :=
      (Nat.mul_eq_zero.mp (by dsimp only [rankVal] at hr0; omega :
        maxLth v * (maxLth v + 1) = 0)).resolve_right (Nat.succ_ne_zero _)
    dsimp only [maxLth] at h3; omega
  | succ r ihr =>
    intro v hvM hv0 hr_le
    by_cases hall_zero : ∀ α ∈ ((gGePBWBasis N ψ).repr v).support, lthAt α dNegOne = 0
    · exact ⟨v, hvM, hv0, hall_zero⟩
    · push Not at hall_zero; obtain ⟨α₀, hα₀, hα₀_ne⟩ := hall_zero
      obtain ⟨k, hk_ne⟩ := shifted_smul_ne_zero_of_exists_lthAt_negOne_pos hN ψ v
        ⟨α₀, hα₀, Nat.pos_of_ne_zero hα₀_ne⟩
      let v' := gGeShiftedOp N ψ (N : ℤ) le_rfl k • v
      have hv'M : v' ∈ M := by
        dsimp only [v']; rw [gGeShiftedOp_def, sub_smul,
          ← TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket, algebraMap_smul]
        exact M.sub_mem (M.lie_mem hvM) (M.smul_mem _ hvM)
      have hsupp_v' : ∀ β ∈ ((gGePBWBasis N ψ).repr v').support,
          ∃ α ∈ ((gGePBWBasis N ψ).repr v).support,
            β ∈ ((gGePBWBasis N ψ).repr
              (gGeShiftedOp N ψ (N : ℤ) le_rfl k • gGePBWBasis N ψ α)).support := by
        intro β hβ; dsimp only [v'] at hβ; conv_lhs at hβ => rw [basis_repr_expansion ψ v]
        rw [Finset.smul_sum, map_sum] at hβ
        obtain ⟨α, hα, hβ_α⟩ := Finset.mem_biUnion.mp (support_finset_sum_subset _ _ hβ)
        rw [smul_comm, LinearEquiv.map_smul] at hβ_α; exact ⟨α, hα, Finsupp.support_smul hβ_α⟩
      have hmax_le : maxLth v' ≤ maxLth v := Finset.sup_le fun β hβ ↦ by
        obtain ⟨α, hα, hβ_α⟩ := hsupp_v' β hβ
        exact le_trans (lth_le_of_mem_support_shifted_smul_gGePBWBasis ψ le_rfl k α β hβ_α)
          (Finset.le_sup (f := lth) hα)
      have hrank_lt : rankVal v' < rankVal v := by
        by_cases hmax_lt : maxLth v' < maxLth v
        · have hneg' := hmax_neg_le v'
          have h2 := Nat.mul_self_le_mul_self (hmax_lt : maxLth v' + 1 ≤ maxLth v)
          dsimp only [rankVal]; nlinarith
        · have hmax_eq : maxLth v' = maxLth v := le_antisymm hmax_le (not_lt.mp hmax_lt)
          have hneg_pos : 1 ≤ maxLthNegOne v := by
            by_contra hneg0; have hneg_eq0 : maxLthNegOne v = 0 := by omega
            obtain ⟨β₀, hβ₀, hβ₀_eq⟩ := Finset.exists_mem_eq_sup
              ((gGePBWBasis N ψ).repr v').support (repr_support_nonempty_of_ne_zero hk_ne) lth
            obtain ⟨α, hα, hβ₀_α⟩ := hsupp_v' β₀ hβ₀
            have hα_le : lth α ≤ maxLth v := Finset.le_sup (f := lth) hα
            have hβ₀_le : lth β₀ ≤ lth α :=
              lth_le_of_mem_support_shifted_smul_gGePBWBasis ψ le_rfl k α β₀ hβ₀_α
            have hβ₀_max : lth β₀ = maxLth v' := hβ₀_eq.symm
            have hα_max : lth α = maxLth v := by omega
            have hα_neg0 : lthAt α dNegOne = 0 := by
              have hle : lthAt α dNegOne ≤ maxLthNegOne v := Finset.le_sup
                (f := fun γ ↦ lthAt γ dNegOne) (Finset.mem_filter.mpr ⟨hα, hα_max⟩)
              omega
            have := (mem_support_shifted_smul_gGePBWBasis_of_lthAt_negOne_eq_zero
              hN ψ k hα_neg0 hβ₀_α).1; omega
          have hneg_lt : maxLthNegOne v' < maxLthNegOne v := by
            suffices hle : maxLthNegOne v' ≤ maxLthNegOne v - 1 by omega
            refine Finset.sup_le fun β hβ ↦ ?_
            obtain ⟨hβ_supp, hβ_lth⟩ := Finset.mem_filter.mp hβ
            obtain ⟨α, hα, hβ_α⟩ := hsupp_v' β hβ_supp
            have hα_le : lth α ≤ maxLth v := Finset.le_sup (f := lth) hα
            have hβ_le : lth β ≤ lth α :=
              lth_le_of_mem_support_shifted_smul_gGePBWBasis ψ le_rfl k α β hβ_α
            have hα_max : lth α = maxLth v := by omega
            by_cases hα_neg0 : lthAt α dNegOne = 0
            · exfalso; have := (mem_support_shifted_smul_gGePBWBasis_of_lthAt_negOne_eq_zero
                hN ψ k hα_neg0 hβ_α).1; omega
            · have hα_pos : 0 < lthAt α dNegOne := Nat.pos_of_ne_zero hα_neg0
              have hα_neg_le : lthAt α dNegOne ≤ maxLthNegOne v := Finset.le_sup
                (f := fun γ ↦ lthAt γ dNegOne) (Finset.mem_filter.mpr ⟨hα, hα_max⟩)
              rcases (shifted_smul_gGePBWBasis_of_lthAt_negOne_pos hN ψ k hα_pos).2.2 β hβ_α
                with ⟨r, _, hβ_eq⟩ | hlt_len
              · have hd_ne : (⟨⟨(N : ℤ) - 1, by omega, by omega⟩, k + r⟩ :
                    PBWMode (LtDeg N)).deg ≠ dNegOne := fun h ↦ by
                  have : (N : ℤ) - 1 = -1 := congrArg Subtype.val h; omega
                have hle1 : Finsupp.single ⟨dNegOne, r⟩ 1 ≤ α := by
                  rw [Finsupp.single_le_iff]; by_contra h0
                  have h0' : α ⟨dNegOne, r⟩ = 0 := by omega
                  have hsub0 : α - Finsupp.single ⟨dNegOne, r⟩ 1 = α := by
                    ext q; by_cases hq : q = ⟨dNegOne, r⟩ <;> simp [hq, h0']
                  have hlth_gt : lth α < lth β := by
                    rw [hβ_eq, hsub0, lth_add, lth_single]; omega
                  omega
                have hadd := congrArg (fun u ↦ lthAt u dNegOne) (tsub_add_cancel_of_le hle1)
                rw [lthAt_add, lthAt_single] at hadd; simp only [↓reduceIte] at hadd
                rw [hβ_eq, lthAt_add, lthAt_single]; simp only [hd_ne, ↓reduceIte, add_zero]
                dsimp only [dNegOne] at hadd hα_neg_le ⊢; omega
              · omega
          dsimp only [rankVal] at hr_le ⊢; rw [hmax_eq]; omega
      exact ihr v' hv'M hk_ne (by omega)

private lemma exists_nonzero_mem_whittakerSpace_gGe_of_ne_bot {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N))
    (M : LieSubmodule ℂ LoopWitt (UniversalWhittakerModule (gGe N) ψ)) (hM : M ≠ ⊥) :
    ∃ w ∈ M, w ≠ 0 ∧ w ∈ whittakerSpace (gGe N) ψ (UniversalWhittakerModule (gGe N) ψ) := by
  let dNegOne : LtDeg N := ⟨-1, by omega, by omega⟩
  obtain ⟨v, hvM, hv0, hall_neg0⟩ := exists_clean_supp_mem_lieSubmodule hN ψ M hM
  let F : Finset (PBWMode (LtDeg N) →₀ ℕ) := ((gGePBWBasis N ψ).repr v).support.biUnion Finset.Iic
  let W_fin : Submodule ℂ (UniversalWhittakerModule (gGe N) ψ) :=
    Submodule.span ℂ ((gGePBWBasis N ψ) '' (F : Set (PBWMode (LtDeg N) →₀ ℕ)))
  have hF_nonneg : ∀ γ ∈ F, ∀ p ∈ γ.support, 0 ≤ p.deg.1 := by
    intro γ hγ p hp; obtain ⟨α, hα, hγα⟩ := Finset.mem_biUnion.mp hγ
    have hp_α : p ∈ α.support := Finsupp.support_mono (Finset.mem_Iic.mp hγα) hp
    have hneg0 := hall_neg0 α hα; have hge1 := p.deg.2.1
    have hne1 : p.deg.1 ≠ -1 := fun h ↦ by
      have hdeg_eq : p.deg = dNegOne := Subtype.ext h
      have hpos : 0 < lthAt α dNegOne := by
        simp only [lthAt_def, Finsupp.sum]; exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨p, hp_α, by simp [hdeg_eq, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_α)]⟩
      dsimp only [dNegOne] at hpos; omega
    omega
  have hv_W : v ∈ W_fin := by
    rw [basis_repr_expansion ψ v]
    exact Submodule.sum_mem W_fin fun α hα ↦ Submodule.smul_mem W_fin _ (Submodule.subset_span
      ⟨α, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_Iic.mpr le_rfl⟩), rfl⟩)
  have hW_inv_x : ∀ (x : gGe N) (u : UniversalWhittakerModule (gGe N) ψ),
      u ∈ W_fin → UniversalEnvelopingAlgebra.ι ℂ (x : LoopWitt) • u ∈ W_fin := by
    intro x u hu
    have hx_span : (x : LoopWitt) ∈ Submodule.span ℂ
        {z : LoopWitt | ∃ (d : ℤ) (hdN : (N : ℤ) ≤ d) (l : ℤ), z = D d (by omega) l} := by
      rw [← loopWittBasis.linearCombination_repr (x : LoopWitt), Finsupp.linearCombination_apply,
        Finsupp.sum]; refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ ?_
      rw [loopWittBasis_apply]
      exact Submodule.subset_span ⟨p.1.1, mem_gGe_repr_support_ge x hp, p.2, rfl⟩
    refine Submodule.span_induction (p := fun z _ ↦ UniversalEnvelopingAlgebra.ι ℂ z • u ∈ W_fin)
      ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, add_smul]; exact W_fin.add_mem h₁ h₂)
      (fun c _ _ h₁ ↦ by rw [map_smul, smul_assoc]; exact W_fin.smul_mem c h₁) hx_span
    rintro _ ⟨d, hdN, l, rfl⟩
    refine Submodule.span_induction (p := fun w _ ↦
        UniversalEnvelopingAlgebra.ι ℂ (D d (by omega) l) • w ∈ W_fin) ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [smul_add]; exact W_fin.add_mem h₁ h₂)
      (fun c _ _ h₁ ↦ by rw [smul_comm]; exact W_fin.smul_mem c h₁) hu
    rintro _ ⟨γ, hγF, rfl⟩; rw [gGePBWBasis_apply]
    let w := γ.toMultiset.sort (· ≤ ·)
    have hw_pair : w.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    refine Submodule.span_mono ?_ (ι_D_smul_pbwMonomial_of_nonneg ψ hdN l w
      (fun q hq ↦ hF_nonneg γ hγF q (mem_supp_of_mem_sort hq)))
    rintro _ ⟨u', hu', rfl⟩; rw [pbwMonomial_sublist_eq_gGePBWBasis ψ hw_pair hu']
    refine ⟨Multiset.toFinsupp (u' : Multiset (PBWMode (LtDeg N))), ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    obtain ⟨α, hα, hγα⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hγF)
    refine ⟨α, hα, Finset.mem_Iic.mpr (le_trans ?_ (Finset.mem_Iic.mp hγα))⟩
    have h1 := toFinsupp_coe_le_of_sublist hu'
    have h2 : Multiset.toFinsupp (w : Multiset (PBWMode (LtDeg N))) = γ := by
      dsimp only [w]; rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
    rwa [h2] at h1
  let W := aEnvelopingOrbit (gGe N) (UniversalWhittakerModule (gGe N) ψ) v
  let φOp := whittakerShiftLieHom (gGe N) ψ (UniversalWhittakerModule (gGe N) ψ)
  have hv_orbit : v ∈ W := Submodule.subset_span ⟨1, by simp⟩
  have hW_le_Wfin : W ≤ W_fin := aEnvelopingOrbit_le_of_lie_mem ψ v W_fin hv_W fun x u hu ↦ by
    rw [TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket]; exact hW_inv_x x u hu
  have hW_le_M : W ≤ (M : Submodule ℂ (UniversalWhittakerModule (gGe N) ψ)) :=
    aEnvelopingOrbit_le_of_lie_mem ψ v (M : Submodule ℂ _) hvM fun _ _ hu ↦ M.lie_mem hu
  have hW_fin : FiniteDimensional ℂ W := by
    have := FiniteDimensional.span_of_finite ℂ
      (Set.Finite.image (gGePBWBasis N ψ) (Finset.finite_toSet F))
    exact Submodule.finiteDimensional_of_le (S₁ := W) (S₂ := W_fin) hW_le_Wfin
  have hW_shift : ∀ (x : gGe N) (u : W), φOp x (u : _) ∈ W := fun x ⟨u, hu⟩ ↦ by
    have hlie_W : ⁅(x : LoopWitt), u⁆ ∈ W := by
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ih₁ ih₂ ↦ by rw [lie_add]; exact W.add_mem ih₁ ih₂)
        (fun c _ _ ih ↦ by rw [lie_smul]; exact W.smul_mem c ih) hu
      rintro _ ⟨w, rfl⟩; dsimp only
      have hact : ⁅(x : LoopWitt), representation ℂ LoopWitt (UniversalWhittakerModule (gGe N) ψ)
            (map ℂ (gGe N).incl w) v⁆ = representation ℂ LoopWitt
          (UniversalWhittakerModule (gGe N) ψ)
          (map ℂ (gGe N).incl (UniversalEnvelopingAlgebra.ι ℂ x * w)) v := by
        rw [map_mul, map_ι, map_mul]; exact (representation_ι_apply ℂ LoopWitt _ _ _).symm
      rw [hact]; exact Submodule.subset_span ⟨UniversalEnvelopingAlgebra.ι ℂ x * w, rfl⟩
    exact W.sub_mem hlie_W (W.smul_mem _ hu)
  have hW_nontriv : Nontrivial W := ⟨⟨⟨v, hv_orbit⟩, 0, fun h ↦ hv0 (congrArg Subtype.val h)⟩⟩
  let instLRM : LieRingModule (gGe N) W :=
    { bracket := fun x u ↦ ⟨φOp x (u : _), hW_shift x u⟩
      add_lie := fun x y u ↦ Subtype.ext (LinearMap.congr_fun (map_add φOp x y) (u : _))
      lie_add := fun _ _ _ ↦ Subtype.ext (map_add _ _ _)
      leibniz_lie := fun x y u ↦ Subtype.ext (by
        have h := LinearMap.congr_fun (φOp.map_lie x y) (u : _)
        simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp]
          at h; exact sub_eq_iff_eq_add.mp h.symm) }
  let instLM : LieModule ℂ (gGe N) W :=
    { smul_lie := fun c x u ↦ Subtype.ext (LinearMap.congr_fun (map_smul φOp c x) (u : _))
      lie_smul := fun _ _ _ ↦ Subtype.ext (map_smul _ _ _) }
  let L' := (LieModule.toEnd ℂ (gGe N) W).range
  have hL'_nilp : ∀ y : L', IsNilpotent (y : Module.End ℂ W) := by
    rintro ⟨-, ⟨x, rfl⟩⟩; refine isNilpotent_of_locallyNilpotent_noetherian _ fun u ↦ ?_
    obtain ⟨n, hn⟩ := whittaker_sub_locallyNilpotent (gGeWhittakerPair N hN).1
      (isWhittakerModule_gGe N ψ) x (u : _)
    refine ⟨n, Subtype.ext ?_⟩
    have hpow : ∀ (k : ℕ) (w : W),
        (((LieModule.toEnd ℂ (gGe N) W x) ^ k) w : _) = ((φOp x)^[k]) (w : _) := fun k ↦ by
      induction k with | zero => intro _; rfl | succ k ihk =>
        intro w; rw [pow_apply_eq_iterate, Function.iterate_succ_apply',
          Function.iterate_succ_apply', ← pow_apply_eq_iterate]; exact congrArg (φOp x) (ihk w)
    exact (hpow n u).trans (by rw [← pow_apply_eq_iterate]; exact hn)
  have hW_isNilp : LieModule.IsNilpotent L' W := LieAlgebra.isEngelian_of_isNoetherian W hL'_nilp
  have hmax_nontriv : Nontrivial (LieModule.maxTrivSubmodule ℂ L' W) :=
    LieModule.nontrivial_max_triv_of_isNilpotent ℂ L' W
  obtain ⟨⟨u, hu⟩, hune0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule ℂ L' W)
  refine ⟨(u : _), hW_le_M u.property, fun h ↦ hune0 (Subtype.ext (Subtype.ext h)), fun x ↦ ?_⟩
  exact sub_eq_zero.mp (congrArg Subtype.val
    ((LieModule.mem_maxTrivSubmodule ℂ L' W u).mp hu ⟨LieModule.toEnd ℂ (gGe N) W x, ⟨x, rfl⟩⟩))

/-- **Theorem 3.3 (Lie irreducibility)**: for $N \ge 1$ and any
Whittaker function $\psi : \mathfrak{g}_{\ge N} \to \mathbb{C}$, the universal Whittaker
$\mathfrak{g}$-module $W(\mathfrak{g}_{\ge N}, \psi)$ is irreducible if and only if
$\psi_{2N-1} \notin \mathcal{E}$ or $\psi_{2N} \notin \mathcal{E}$. -/
theorem isIrreducible_universalWhittakerModule_gGe_iff {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) :
    LieModule.IsIrreducible ℂ LoopWitt (UniversalWhittakerModule (gGe N) ψ) ↔
      gGeModeFun N ψ (2 * (N : ℤ) - 1) (by omega) ∉ expPolySubmodule ∨
        gGeModeFun N ψ (2 * (N : ℤ)) (by omega) ∉ expPolySubmodule := by
  refine ⟨fun hirr ↦ ?_, fun hor ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    exact isReducible_gGe_of_mem_expPolySubmodule hN ψ hnot.1 hnot.2 hirr
  · have hwhit_le : whittakerSpace (gGe N) ψ (UniversalWhittakerModule (gGe N) ψ) ≤
        Submodule.span ℂ ({whittakerGen (gGe N) ψ} : Set _) := by
      rcases hor with h2N1 | h2N
      · by_cases h2N_mem : gGeModeFun N ψ (2 * (N : ℤ)) (by omega) ∈ expPolySubmodule
        · exact whittakerSpace_le_span_of_not_mem_two_mul_sub_one hN ψ h2N_mem h2N1
        · exact whittakerSpace_le_span_of_two_mul_not_mem hN ψ h2N_mem
      · exact whittakerSpace_le_span_of_two_mul_not_mem hN ψ h2N
    have : Nontrivial (UniversalWhittakerModule (gGe N) ψ) :=
      ⟨⟨whittakerGen (gGe N) ψ, 0, whittakerGen_gGe_ne_zero N ψ⟩⟩
    refine LieModule.IsIrreducible.mk fun M hM ↦ ?_
    obtain ⟨v, hvM, hv0, hvφ⟩ := exists_nonzero_mem_whittakerSpace_gGe_of_ne_bot hN ψ M hM
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hwhit_le hvφ)
    have hc0 : c ≠ 0 := fun hc ↦ hv0 (by simp [hc])
    have hwM : whittakerGen (gGe N) ψ ∈ M := by simpa [inv_smul_smul₀ hc0] using M.smul_mem c⁻¹ hvM
    rw [eq_top_iff, ← lieSpan_whittakerGen_eq_top (gGe N) ψ]
    exact LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hwM)

/-- **Theorem 3.3 (module simplicity)**: for $N \ge 1$ and any
Whittaker function $\psi : \mathfrak{g}_{\ge N} \to \mathbb{C}$, the universal Whittaker
$\mathfrak{g}$-module $W(\mathfrak{g}_{\ge N}, \psi)$ is simple over $U(\mathfrak{g})$ if and
only if $\psi_{2N-1} \notin \mathcal{E}$ or $\psi_{2N} \notin \mathcal{E}$. -/
theorem isSimpleModule_universalWhittakerModule_gGe_iff {N : ℕ} (hN : 1 ≤ N)
    (ψ : WhittakerFunction (gGe N)) :
    IsSimpleModule (UniversalEnvelopingAlgebra ℂ LoopWitt) (UniversalWhittakerModule (gGe N) ψ) ↔
      gGeModeFun N ψ (2 * (N : ℤ) - 1) (by omega) ∉ expPolySubmodule ∨
        gGeModeFun N ψ (2 * (N : ℤ)) (by omega) ∉ expPolySubmodule := by
  rw [← TauCeti.UniversalEnvelopingAlgebra.isIrreducible_iff_isSimpleModule (fun z m ↦
    (TauCeti.UniversalEnvelopingAlgebra.asLieRingModule_bracket ℂ LoopWitt _ z m).symm)]
  exact isIrreducible_universalWhittakerModule_gGe_iff hN ψ

end Papers.arxiv_2509_24574
