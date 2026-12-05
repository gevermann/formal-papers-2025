module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moussa Ahmia, José L. Ramírez, Diego
   Villamizar, "Inversions in Colored Permutations, Derangements, and Involutions",
   arXiv:2505.01550, https://arxiv.org/abs/2505.01550, DOI:
   https://doi.org/10.1016/j.aam.2025.102999. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01550.ColoredInvolutions
import Mathlib.Data.Finset.Sort

/-!
# Total Inversions in Classical and Colored Involutions

This module formalizes the second half of Section 5 of `main.tex`
(`arXiv:2505.01550`), computing the total number of colored inversions $i_n^{(c)}$ over all
colored involutions $I_{c,n}$:

* `Papers.arxiv_2505_01550.totalInvolutionInv`: $i_n^{(c)} = \sum_{\sigma \in I_{c,n}}
  \mathrm{inv}_c(\sigma)$, with its $A + B + c \cdot C$ decomposition
  (`totalInvolutionInv_eq_decompose`).
* `Papers.arxiv_2505_01550.totalInvolutionInv_one`: the classical $c = 1$ formula
  $i_n^{(1)} = \binom{n}{2} r_{n-2}^{(1)} + 2\binom{n}{3} r_{n-3}^{(1)} +
  6\binom{n}{4} r_{n-4}^{(1)}$.
* `Papers.arxiv_2505_01550.totalInvolutionInv_eq_nat` and `totalInvolutionInv_eq`:
  exact formulas for $i_n^{(c)}$ in `ℕ` and `ℚ`, proved via the $A, B, C$ decomposition
  (`totalInvolutionUnderlyingInv_eq`, `totalInvolutionColorSum_eq`,
  `totalInvolutionCoinvColor_eq`).
* Table 4 verifications (`table4_small_decide_checks`, `table4_checks_c1_to_c3`,
  `table4_checks_c4_to_c6`, `table4_checks_c7_to_c9`).

## Source correspondence

Section 5 of `main.tex` (`arXiv:2505.01550`), lines 733–832:
* Lines 733–757 (`\ref{lemmaInvolutions}`): `totalInvolutionInv`, `totalInvolutionInv_one`.
* Lines 760–809 (`i_n^{(c)}`, $A$, $B$, $C$): `totalInvolutionInv_eq_decompose`,
  `totalInvolutionUnderlyingInv_eq`, `totalInvolutionColorSum_eq`,
  `totalInvolutionCoinvColor_eq`, `totalInvolutionInv_eq_nat`, `totalInvolutionInv_eq`.
* Lines 811–832 (Table 4): `table4_small_decide_checks`, `table4_checks_c1_to_c3`,
  `table4_checks_c4_to_c6`, `table4_checks_c7_to_c9`.

## Formalization Notes

* Line 743 prints $\sigma_j > \sigma_i$ in the middle sum for $i_n^{(1)}$ while writing
  $\sigma_i > \sigma_j$ on the right and in the definition of $\mathrm{inv}$; the proof and
  result use the standard inversion condition $\sigma_i > \sigma_j$.
-/

public section

namespace Papers.arxiv_2505_01550

open ColoredPerm

section Decomposition

/-- Total colored inversions $i_n^{(c)} = \sum_{\sigma \in I_{c,n}} \mathrm{inv}_c(\sigma)$. -/
def totalInvolutionInv (c n : ℕ) [NeZero c] : ℕ :=
  ∑ σ ∈ coloredInvolutions c n, σ.coloredInv

theorem totalInvolutionInv_def (c n : ℕ) [NeZero c] :
    totalInvolutionInv c n = ∑ σ ∈ coloredInvolutions c n, σ.coloredInv := by rfl

/-- Underlying permutation inversion sum $A = \sum_{\sigma \in I_{c,n}} \mathrm{inv}(|\sigma|)$. -/
def totalInvolutionUnderlyingInv (c n : ℕ) [NeZero c] : ℕ :=
  ∑ σ ∈ coloredInvolutions c n, invCount σ.perm

theorem totalInvolutionUnderlyingInv_def (c n : ℕ) [NeZero c] :
    totalInvolutionUnderlyingInv c n = ∑ σ ∈ coloredInvolutions c n, invCount σ.perm := by rfl

/-- Color-sum contribution $B = \sum_{\sigma \in I_{c,n}} \mathrm{col}(\sigma)$. -/
def totalInvolutionColorSum (c n : ℕ) [NeZero c] : ℕ :=
  ∑ σ ∈ coloredInvolutions c n, σ.colorSum

theorem totalInvolutionColorSum_def (c n : ℕ) [NeZero c] :
    totalInvolutionColorSum c n = ∑ σ ∈ coloredInvolutions c n, σ.colorSum := by rfl

/-- Nonzero-color coinversion count $C = \sum_{\sigma \in I_{c,n}}
|\{(i, j) : i < j,\, \sigma_i < \sigma_j,\, c_j \ne 0\}|$. -/
def totalInvolutionCoinvColor (c n : ℕ) [NeZero c] : ℕ :=
  ∑ σ ∈ coloredInvolutions c n,
    (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0).card

theorem totalInvolutionCoinvColor_def (c n : ℕ) [NeZero c] :
    totalInvolutionCoinvColor c n = ∑ σ ∈ coloredInvolutions c n,
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0).card := by rfl

/-- Decomposition $i_n^{(c)} = A + B + c \cdot C$. -/
theorem totalInvolutionInv_eq_decompose (c n : ℕ) [NeZero c] :
    totalInvolutionInv c n =
      totalInvolutionUnderlyingInv c n + totalInvolutionColorSum c n +
        c * totalInvolutionCoinvColor c n := by
  simp only [totalInvolutionInv_def, totalInvolutionUnderlyingInv_def, totalInvolutionColorSum_def,
    totalInvolutionCoinvColor_def, ColoredPerm.coloredInv_def, Finset.sum_add_distrib,
    Finset.mul_sum]

end Decomposition

section RestrictionBijection

private noncomputable def splitSumEquiv {n k : ℕ} (S : Finset (Fin n)) (hk : S.card = k) :
    Fin k ⊕ Fin (n - k) ≃ Fin n :=
  let eIn := S.orderIsoOfFin hk
  let eOut := (Sᶜ : Finset (Fin n)).orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hk])
  { toFun := Sum.elim (fun u ↦ (eIn u).1) (fun v ↦ (eOut v).1)
    invFun := fun x ↦ if hx : x ∈ S then Sum.inl (eIn.symm ⟨x, hx⟩)
      else Sum.inr (eOut.symm ⟨x, Finset.mem_compl.mpr hx⟩)
    left_inv := fun s ↦ by
      rcases s with u | v <;> dsimp only
      · split_ifs with h
        · exact congrArg Sum.inl (eIn.symm_apply_apply u)
        · exact absurd (eIn u).2 h
      · split_ifs with h
        · exact absurd h (Finset.mem_compl.mp (eOut v).2)
        · exact congrArg Sum.inr (eOut.symm_apply_apply v)
    right_inv := fun x ↦ by
      dsimp only; split_ifs with hx
      · exact congrArg Subtype.val (eIn.apply_symm_apply ⟨x, hx⟩)
      · exact congrArg Subtype.val (eOut.apply_symm_apply ⟨x, Finset.mem_compl.mpr hx⟩) }

private lemma perm_notMem_of_involution_mapsTo {n : ℕ} {p : Equiv.Perm (Fin n)} (hp2 : p ^ 2 = 1)
    {S : Finset (Fin n)} (hS : ∀ x ∈ S, p x ∈ S) {x : Fin n} (hx : x ∉ S) : p x ∉ S := by
  intro hmem
  have hp_sq : p * p = 1 := by rwa [← sq]
  have hback := hS (p x) hmem
  rw [← Equiv.Perm.mul_apply, DFunLike.congr_fun hp_sq x] at hback; exact hx hback

private noncomputable def splitOnSetEquiv (c : ℕ) [NeZero c] {n k : ℕ} (S : Finset (Fin n))
    (hk : S.card = k) :
    {σ : ColoredPerm c n // IsColoredInvolution σ ∧ ∀ x ∈ S, σ.perm x ∈ S} ≃
      {τ₁ : ColoredPerm c k // IsColoredInvolution τ₁} ×
        {τ₂ : ColoredPerm c (n - k) // IsColoredInvolution τ₂} :=
  let eSum := splitSumEquiv S hk
  let eIn := S.orderIsoOfFin hk
  let eOut := (Sᶜ : Finset (Fin n)).orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hk])
  { toFun := fun σ ↦
      have hnotS : ∀ {x}, x ∉ S → σ.1.perm x ∉ S :=
        perm_notMem_of_involution_mapsTo σ.2.1.perm_sq_eq_one σ.2.2
      let p1 : Equiv.Perm (Fin k) :=
        { toFun := fun u ↦ eIn.symm ⟨σ.1.perm (eIn u).1, σ.2.2 _ (eIn u).2⟩
          invFun := fun u ↦ eIn.symm ⟨σ.1.perm (eIn u).1, σ.2.2 _ (eIn u).2⟩
          left_inv := fun u ↦ eIn.injective (Subtype.ext (by
            simp [eIn.apply_symm_apply, σ.2.1.perm_apply_apply]))
          right_inv := fun u ↦ eIn.injective (Subtype.ext (by
            simp [eIn.apply_symm_apply, σ.2.1.perm_apply_apply])) }
      let p2 : Equiv.Perm (Fin (n - k)) :=
        { toFun := fun v ↦ eOut.symm ⟨σ.1.perm (eOut v).1,
            Finset.mem_compl.mpr (hnotS (Finset.mem_compl.mp (eOut v).2))⟩
          invFun := fun v ↦ eOut.symm ⟨σ.1.perm (eOut v).1,
            Finset.mem_compl.mpr (hnotS (Finset.mem_compl.mp (eOut v).2))⟩
          left_inv := fun v ↦ eOut.injective (Subtype.ext (by
            simp [eOut.apply_symm_apply, σ.2.1.perm_apply_apply]))
          right_inv := fun v ↦ eOut.injective (Subtype.ext (by
            simp [eOut.apply_symm_apply, σ.2.1.perm_apply_apply])) }
      (⟨⟨p1, fun u ↦ σ.1.col (eIn u).1⟩, by
          rw [isColoredInvolution_iff]; refine ⟨Equiv.Perm.ext fun u ↦ ?_, fun u ↦ ?_⟩
          · rw [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]; exact p1.left_inv u
          · have hpi : (eIn (p1 u)).1 = σ.1.perm (eIn u).1 :=
              congrArg Subtype.val (eIn.apply_symm_apply _)
            dsimp only; rw [hpi]; exact σ.2.1.col_add_col_perm (eIn u).1⟩,
        ⟨⟨p2, fun v ↦ σ.1.col (eOut v).1⟩, by
          rw [isColoredInvolution_iff]; refine ⟨Equiv.Perm.ext fun v ↦ ?_, fun v ↦ ?_⟩
          · rw [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]; exact p2.left_inv v
          · have hpi : (eOut (p2 v)).1 = σ.1.perm (eOut v).1 :=
              congrArg Subtype.val (eOut.apply_symm_apply _)
            dsimp only; rw [hpi]; exact σ.2.1.col_add_col_perm (eOut v).1⟩)
    invFun := fun ⟨τ₁, τ₂⟩ ↦
      let p : Equiv.Perm (Fin n) := eSum.permCongr (Equiv.sumCongr τ₁.1.perm τ₂.1.perm)
      have hps : ∀ s, p (eSum s) = eSum (Equiv.sumCongr τ₁.1.perm τ₂.1.perm s) := fun s ↦ by
        simp [p, Equiv.permCongr_apply]
      ⟨⟨p, fun x ↦ Sum.elim τ₁.1.col τ₂.1.col (eSum.symm x)⟩, by
        rw [isColoredInvolution_iff]; refine ⟨Equiv.Perm.ext fun i ↦ ?_, fun i ↦ ?_⟩
        · obtain ⟨s, rfl⟩ := eSum.surjective i
          rw [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hps, hps]
          rcases s with u | v <;> simp [τ₁.2.perm_apply_apply, τ₂.2.perm_apply_apply]
        · obtain ⟨s, rfl⟩ := eSum.surjective i
          rw [hps]; simp only [eSum.symm_apply_apply]
          rcases s with u | v
          · exact τ₁.2.col_add_col_perm u
          · exact τ₂.2.col_add_col_perm v,
        fun x hx ↦ by
          have hs : eSum (Sum.inl (eIn.symm ⟨x, hx⟩)) = x :=
            congrArg Subtype.val (eIn.apply_symm_apply ⟨x, hx⟩)
          rw [← hs, hps]; exact (eIn _).2⟩
    left_inv := fun σ ↦ Subtype.ext (ColoredPerm.ext
      (Equiv.Perm.ext fun x ↦ by
        obtain ⟨s, rfl⟩ := eSum.surjective x
        simp only [Equiv.permCongr_apply, eSum.symm_apply_apply]
        rcases s with u | v
        · exact congrArg Subtype.val (eIn.apply_symm_apply _)
        · exact congrArg Subtype.val (eOut.apply_symm_apply _))
      (funext fun x ↦ by
        obtain ⟨s, rfl⟩ := eSum.surjective x
        simp only [eSum.symm_apply_apply]; rcases s with u | v <;> rfl))
    right_inv := fun ⟨τ₁, τ₂⟩ ↦ Prod.ext
      (Subtype.ext (ColoredPerm.ext
        (Equiv.Perm.ext fun u ↦ by
          have hpu : (eSum.permCongr (Equiv.sumCongr τ₁.1.perm τ₂.1.perm)) (eIn u).1 =
              (eIn (τ₁.1.perm u)).1 := by
            change (eSum.permCongr (Equiv.sumCongr τ₁.1.perm τ₂.1.perm)) (eSum (Sum.inl u)) = _
            simp [Equiv.permCongr_apply]; rfl
          apply eIn.injective; apply Subtype.ext
          exact (congrArg Subtype.val (eIn.apply_symm_apply _)).trans hpu)
        (funext fun u ↦ by
          change Sum.elim τ₁.1.col τ₂.1.col (eSum.symm (eSum (Sum.inl u))) = τ₁.1.col u
          rw [eSum.symm_apply_apply]; rfl)))
      (Subtype.ext (ColoredPerm.ext
        (Equiv.Perm.ext fun v ↦ by
          have hpv : (eSum.permCongr (Equiv.sumCongr τ₁.1.perm τ₂.1.perm)) (eOut v).1 =
              (eOut (τ₂.1.perm v)).1 := by
            change (eSum.permCongr (Equiv.sumCongr τ₁.1.perm τ₂.1.perm)) (eSum (Sum.inr v)) = _
            simp [Equiv.permCongr_apply]; rfl
          apply eOut.injective; apply Subtype.ext
          exact (congrArg Subtype.val (eOut.apply_symm_apply _)).trans hpv)
        (funext fun v ↦ by
          change Sum.elim _ τ₂.1.col (eSum.symm (eSum (Sum.inr v))) = τ₂.1.col v
          rw [eSum.symm_apply_apply]; rfl))) }

private lemma splitOnSetEquiv_fst_perm (c : ℕ) [NeZero c] {n k : ℕ} (S : Finset (Fin n))
    (hk : S.card = k) (σ : {σ : ColoredPerm c n // IsColoredInvolution σ ∧ ∀ x ∈ S, σ.perm x ∈ S})
    (u : Fin k) :
    (S.orderIsoOfFin hk ((splitOnSetEquiv c S hk σ).1.1.perm u)).1 =
      σ.1.perm (S.orderIsoOfFin hk u).1 := by
  dsimp only [splitOnSetEquiv]; exact congrArg Subtype.val ((S.orderIsoOfFin hk).apply_symm_apply _)

private lemma splitOnSetEquiv_fst_col (c : ℕ) [NeZero c] {n k : ℕ} (S : Finset (Fin n))
    (hk : S.card = k) (σ : {σ : ColoredPerm c n // IsColoredInvolution σ ∧ ∀ x ∈ S, σ.perm x ∈ S})
    (u : Fin k) :
    (splitOnSetEquiv c S hk σ).1.1.col u = σ.1.col (S.orderIsoOfFin hk u).1 := by
  dsimp only [splitOnSetEquiv]; rfl

end RestrictionBijection

section KernelAndPairSum

private lemma orbit_mapsTo {n : ℕ} {p : Equiv.Perm (Fin n)} (hp2 : p ^ 2 = 1) (a b : Fin n) :
    ∀ x ∈ ({a, b, p a, p b} : Finset (Fin n)), p x ∈ ({a, b, p a, p b} : Finset (Fin n)) := by
  have hp_sq : p * p = 1 := by rwa [← sq]
  have hpp : ∀ y, p (p y) = y := fun y ↦ DFunLike.congr_fun hp_sq y
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl (hpp a)
  · exact Or.inr (Or.inl (hpp b))

private def kernelSum (c k : ℕ) [NeZero c]
    (Q : ∀ {m : ℕ}, ColoredPerm c m → Fin m × Fin m → Prop)
    [∀ {m} (σ : ColoredPerm c m) (p : Fin m × Fin m), Decidable (Q σ p)] : ℕ :=
  (Finset.univ.filter fun y : ColoredPerm c k × (Fin k × Fin k) ↦
    IsColoredInvolution y.1 ∧ y.2.1 < y.2.2 ∧
      ({y.2.1, y.2.2, y.1.perm y.2.1, y.1.perm y.2.2} : Finset (Fin k)) = Finset.univ ∧
      Q y.1 y.2).card

private lemma sum_filter_pairs_eq (c n : ℕ) [NeZero c]
    (Q : ∀ {m : ℕ}, ColoredPerm c m → Fin m × Fin m → Prop)
    [∀ {m} (σ : ColoredPerm c m) (p : Fin m × Fin m), Decidable (Q σ p)]
    (hQ : ∀ {n k : ℕ} (S : Finset (Fin n)) (hk : S.card = k)
      (σ : {σ : ColoredPerm c n // IsColoredInvolution σ ∧ ∀ x ∈ S, σ.perm x ∈ S})
      (u v : Fin k),
      Q σ.1 ((S.orderIsoOfFin hk u).1, (S.orderIsoOfFin hk v).1) ↔
        Q (splitOnSetEquiv c S hk σ).1.1 (u, v)) :
    (∑ σ ∈ coloredInvolutions c n,
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ Q σ p).card) =
      n.choose 2 * coloredInvolutionCount c (n - 2) * kernelSum c 2 Q +
        n.choose 3 * coloredInvolutionCount c (n - 3) * kernelSum c 3 Q +
        n.choose 4 * coloredInvolutionCount c (n - 4) * kernelSum c 4 Q := by
  let Pairs := Finset.univ.filter fun x : ColoredPerm c n × (Fin n × Fin n) ↦
    IsColoredInvolution x.1 ∧ x.2.1 < x.2.2 ∧ Q x.1 x.2
  have hLHS :
      (∑ σ ∈ coloredInvolutions c n,
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ Q σ p).card) = Pairs.card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, coloredInvolutions_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : IsColoredInvolution σ
    · simp only [hσ, ↓reduceIte, true_and, Finset.card_filter]
    · simp [hσ]
  rw [hLHS]
  let orb (x : ColoredPerm c n × (Fin n × Fin n)) : Finset (Fin n) :=
    {x.2.1, x.2.2, x.1.perm x.2.1, x.1.perm x.2.2}
  have hmap : Set.MapsTo orb Pairs (Finset.univ : Finset (Finset (Fin n))) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hfib : ∀ (k : ℕ), ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      (Pairs.filter fun x ↦ orb x = S).card =
        if k = 2 ∨ k = 3 ∨ k = 4 then
          coloredInvolutionCount c (n - k) * kernelSum c k Q
        else 0 := by
    intro k S hS
    have hk : S.card = k := (Finset.mem_powersetCard.mp hS).2
    by_cases hk234 : k = 2 ∨ k = 3 ∨ k = 4
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk234 h]
      let eIn := S.orderIsoOfFin hk
      have hcard_lhs : (Pairs.filter fun x ↦ orb x = S).card =
          Fintype.card {x : ColoredPerm c n × (Fin n × Fin n) //
            IsColoredInvolution x.1 ∧ x.2.1 < x.2.2 ∧ Q x.1 x.2 ∧ orb x = S} := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [Pairs, and_assoc])
      have hcard_rhs : coloredInvolutionCount c (n - k) * kernelSum c k Q =
          Fintype.card ({y : ColoredPerm c k × (Fin k × Fin k) //
            IsColoredInvolution y.1 ∧ y.2.1 < y.2.2 ∧
              ({y.2.1, y.2.2, y.1.perm y.2.1, y.1.perm y.2.2} : Finset (Fin k)) = Finset.univ ∧
              Q y.1 y.2} × {τ₂ : ColoredPerm c (n - k) // IsColoredInvolution τ₂}) := by
        rw [Fintype.card_prod, mul_comm, coloredInvolutionCount_def, kernelSum, ← Fintype.card_coe,
          ← Fintype.card_coe]
        congr 1
        · exact Fintype.card_congr (Equiv.subtypeEquivRight fun y ↦ by simp)
        · exact Fintype.card_congr (Equiv.subtypeEquivRight fun τ ↦ by simp)
      rw [hcard_lhs, hcard_rhs]
      have horb_eq : ∀ (σ : {σ : ColoredPerm c n // IsColoredInvolution σ ∧ ∀ z ∈ S, σ.perm z ∈ S})
          (u v : Fin k),
          ({(eIn u).1, (eIn v).1, σ.1.perm (eIn u).1, σ.1.perm (eIn v).1} : Finset (Fin n)) = S ↔
            ({u, v, (splitOnSetEquiv c S hk σ).1.1.perm u,
              (splitOnSetEquiv c S hk σ).1.1.perm v} : Finset (Fin k)) = Finset.univ := by
        intro σ u v
        have h1 := splitOnSetEquiv_fst_perm c S hk σ u
        have h2 := splitOnSetEquiv_fst_perm c S hk σ v
        rw [Finset.ext_iff, Finset.ext_iff]
        constructor
        · intro h w
          simp only [Finset.mem_univ, iff_true, Finset.mem_insert, Finset.mem_singleton]
          have hw := (h (eIn w).1).mpr (eIn w).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with hw | hw | hw | hw
          · exact Or.inl (eIn.injective (Subtype.ext hw))
          · exact Or.inr (Or.inl (eIn.injective (Subtype.ext hw)))
          · exact Or.inr (Or.inr (Or.inl (eIn.injective (Subtype.ext (by rw [h1, hw])))))
          · exact Or.inr (Or.inr (Or.inr (eIn.injective (Subtype.ext (by rw [h2, hw])))))
        · intro h z; constructor
          · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact (eIn u).2
            · exact (eIn v).2
            · exact σ.2.2 _ (eIn u).2
            · exact σ.2.2 _ (eIn v).2
          · intro hz
            have hw := (h (eIn.symm ⟨z, hz⟩)).mpr (Finset.mem_univ _)
            have heq : (eIn (eIn.symm ⟨z, hz⟩)).1 = z :=
              congrArg Subtype.val (eIn.apply_symm_apply ⟨z, hz⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
            rcases hw with hw | hw | hw | hw
            · left; rw [← heq, hw]
            · right; left; rw [← heq, hw]
            · right; right; left; rw [← heq, hw, h1]
            · right; right; right; rw [← heq, hw, h2]
      refine Fintype.card_congr
        { toFun := fun x ↦
            have horbx : orb x.1 = S := x.2.2.2.2
            have hS_inv : ∀ z ∈ S, x.1.1.perm z ∈ S := fun z hz ↦ by
              have hz' : z ∈ orb x.1 := by rw [horbx]; exact hz
              have hmem : x.1.1.perm z ∈ orb x.1 :=
                orbit_mapsTo x.2.1.perm_sq_eq_one x.1.2.1 x.1.2.2 z hz'
              rw [horbx] at hmem; exact hmem
            have hp1_mem : x.1.2.1 ∈ S := by
              have hmem : x.1.2.1 ∈ orb x.1 := Finset.mem_insert_self _ _
              rwa [horbx] at hmem
            have hp2_mem : x.1.2.2 ∈ S := by
              have hmem : x.1.2.2 ∈ orb x.1 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
              rwa [horbx] at hmem
            let σ' : {σ : ColoredPerm c n // IsColoredInvolution σ ∧ ∀ z ∈ S, σ.perm z ∈ S} :=
              ⟨x.1.1, x.2.1, hS_inv⟩
            let sp := splitOnSetEquiv c S hk σ'
            let u := eIn.symm ⟨x.1.2.1, hp1_mem⟩; let v := eIn.symm ⟨x.1.2.2, hp2_mem⟩
            have hu : (eIn u).1 = x.1.2.1 :=
              congrArg Subtype.val (eIn.apply_symm_apply ⟨x.1.2.1, hp1_mem⟩)
            have hv : (eIn v).1 = x.1.2.2 :=
              congrArg Subtype.val (eIn.apply_symm_apply ⟨x.1.2.2, hp2_mem⟩)
            (⟨(sp.1.1, (u, v)), sp.1.2,
                by rw [← eIn.strictMono.lt_iff_lt, Subtype.mk_lt_mk, hu, hv]; exact x.2.2.1,
                (horb_eq σ' u v).mp (by rw [hu, hv]; exact horbx),
                (hQ S hk σ' u v).mp (by rw [hu, hv]; exact x.2.2.2.1)⟩, sp.2)
          invFun := fun z ↦
            let τ₁ : {τ : ColoredPerm c k // IsColoredInvolution τ} := ⟨z.1.1.1, z.1.2.1⟩
            let σ := (splitOnSetEquiv c S hk).symm (τ₁, z.2)
            let u := z.1.1.2.1; let v := z.1.1.2.2
            have hsp : (splitOnSetEquiv c S hk σ).1.1 = τ₁.1 :=
              congrArg (fun p ↦ p.1.1) ((splitOnSetEquiv c S hk).apply_symm_apply (τ₁, z.2))
            ⟨(σ.1, ((eIn u).1, (eIn v).1)), σ.2.1, eIn.strictMono z.1.2.2.1,
              (hQ S hk σ u v).mpr (by rw [hsp]; exact z.1.2.2.2.2),
              (horb_eq σ u v).mpr (by rw [congrArg ColoredPerm.perm hsp]; exact z.1.2.2.2.1)⟩
          left_inv := fun x ↦ Subtype.ext (Prod.ext
            (congrArg (fun z ↦ z.1) ((splitOnSetEquiv c S hk).left_inv
              ⟨x.1.1, x.2.1, fun z hz ↦ by
                have hz' : z ∈ orb x.1 := by rw [x.2.2.2.2]; exact hz
                have h : x.1.1.perm z ∈ orb x.1 :=
                  orbit_mapsTo x.2.1.perm_sq_eq_one x.1.2.1 x.1.2.2 z hz'
                rw [x.2.2.2.2] at h; exact h⟩))
            (Prod.ext (congrArg Subtype.val (eIn.apply_symm_apply _))
              (congrArg Subtype.val (eIn.apply_symm_apply _))))
          right_inv := fun ⟨z1, z2⟩ ↦ by
            refine Prod.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_
            · exact congrArg (fun p ↦ p.1.1)
                ((splitOnSetEquiv c S hk).right_inv (⟨z1.1.1, z1.2.1⟩, z2))
            · dsimp only; exact eIn.symm_apply_apply z1.1.2.1
            · dsimp only; exact eIn.symm_apply_apply z1.1.2.2
            · dsimp only; exact congrArg Prod.snd
                ((splitOnSetEquiv c S hk).right_inv (⟨z1.1.1, z1.2.1⟩, z2)) }
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk234), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro x hx hS_eq
      have hx' := Finset.mem_filter.mp hx
      have hsub : {x.2.1, x.2.2} ⊆ orb x := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have h2_le : 2 ≤ (orb x).card := by
        rw [← Finset.card_pair (ne_of_lt hx'.2.2.1)]; exact Finset.card_le_card hsub
      have h_le4 : (orb x).card ≤ 4 := by
        have h1 := Finset.card_insert_le x.2.1 {x.2.2, x.1.perm x.2.1, x.1.perm x.2.2}
        have h2 := Finset.card_insert_le x.2.2 {x.1.perm x.2.1, x.1.perm x.2.2}
        have h3 : ({x.1.perm x.2.1, x.1.perm x.2.2} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        change ({x.2.1, x.2.2, x.1.perm x.2.1, x.1.perm x.2.2} : Finset (Fin n)).card ≤ 4
        omega
      rw [hS_eq, hk] at h2_le h_le4; omega
  have hpart : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.range (n + 1)).biUnion
        (fun k ↦ Finset.powersetCard k (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    exact ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ), rfl⟩
  rw [hpart, Finset.sum_biUnion]
  · have hsum_k : ∀ k ∈ Finset.range (n + 1),
        (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          (Pairs.filter fun x ↦ orb x = S).card) =
          if k = 2 ∨ k = 3 ∨ k = 4 then
            n.choose k * coloredInvolutionCount c (n - k) * kernelSum c k Q
          else 0 := fun k _ ↦ by
      rw [Finset.sum_congr rfl (hfib k), Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsum_k]
    have hsplit_range : ∀ N : ℕ, (∑ k ∈ Finset.range N,
        if k = 2 ∨ k = 3 ∨ k = 4 then
          n.choose k * coloredInvolutionCount c (n - k) * kernelSum c k Q
        else 0) =
        (if 2 < N then n.choose 2 * coloredInvolutionCount c (n - 2) * kernelSum c 2 Q else 0) +
        (if 3 < N then n.choose 3 * coloredInvolutionCount c (n - 3) * kernelSum c 3 Q else 0) +
        (if 4 < N then n.choose 4 * coloredInvolutionCount c (n - 4) * kernelSum c 4 Q else 0) := by
      intro N; induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; rcases m with _ | _ | _ | _ | _ | m <;> simp
    rw [hsplit_range (n + 1)]
    rcases n with _ | _ | _ | _ | n <;> simp [Nat.choose_eq_zero_of_lt]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun S hSi hSj ↦
      hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)

end KernelAndPairSum

section ColorCountingAndAC

private lemma fin_add_self_eq_zero_iff {c : ℕ} [NeZero c] (x : Fin c) :
    x + x = 0 ↔ x.val = 0 ∨ (Even c ∧ x.val = c / 2) := by
  constructor
  · intro h
    have hv := congrArg Fin.val h; rw [Fin.val_add, Fin.val_zero] at hv
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hv
    have hlt : x.val + x.val < 2 * c := by have := x.isLt; omega
    rcases k with _ | _ | k
    · left; omega
    · right; exact ⟨⟨x.val, by omega⟩, by omega⟩
    · exfalso; nlinarith
  · rintro (h0 | ⟨⟨m, hm⟩, hhalf⟩)
    · ext; change (x.val + x.val) % c = 0; simp [h0]
    · ext; change (x.val + x.val) % c = 0; have hx : x.val = m := by omega
      simp [hx, hm, ← two_mul]

private lemma card_fin_add_self_eq_zero (c : ℕ) [NeZero c] :
    Fintype.card {x : Fin c // x + x = 0} = if Even c then 2 else 1 := by
  by_cases hc : Even c
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    obtain ⟨m, hm⟩ := hc
    have hm_pos : 0 < m := by have := NeZero.ne c; omega
    let x0 : Fin c := ⟨0, by omega⟩
    let xm : Fin c := ⟨m, by omega⟩
    have hx0 : x0 + x0 = 0 := (fin_add_self_eq_zero_iff x0).mpr (Or.inl rfl)
    have hxm : xm + xm = 0 :=
      (fin_add_self_eq_zero_iff xm).mpr (Or.inr ⟨⟨m, hm⟩, by simp [xm]; omega⟩)
    rw [← Fintype.card_fin 2]
    refine Fintype.card_congr
      { toFun := fun x ↦ if x.1.val = 0 then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨x0, hx0⟩ else ⟨xm, hxm⟩
        left_inv := fun x ↦ Subtype.ext (by
          dsimp only
          by_cases h0 : x.1.val = 0
          · simp only [h0, ↓reduceIte]; exact Fin.ext h0.symm
          · simp only [h0, ↓reduceIte, one_ne_zero]
            rcases (fin_add_self_eq_zero_iff x.1).mp x.2 with h | ⟨_, hhalf⟩
            · exact absurd h h0
            · exact Fin.ext (by simp [xm]; omega))
        right_inv := fun i ↦ by
          fin_cases i
          · simp [x0]
          · dsimp only; rw [ite_eq_right_iff.mpr (by simp [xm]; omega)]; rfl }
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    refine Fintype.card_eq_one_iff.mpr
      ⟨⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne c)⟩, zero_add 0⟩, fun y ↦ Subtype.ext (Fin.ext (by
        rcases (fin_add_self_eq_zero_iff y.1).mp y.2 with h0 | ⟨he, _⟩
        · exact h0
        · exact absurd he hc))⟩

private lemma card_fin_add_self_eq_zero_ne (c : ℕ) [NeZero c] :
    Fintype.card {x : Fin c // x + x = 0 ∧ x.val ≠ 0} = if Even c then 1 else 0 := by
  have hsplit : Fintype.card {x : Fin c // x + x = 0} =
      Fintype.card {x : Fin c // x + x = 0 ∧ x.val = 0} +
        Fintype.card {x : Fin c // x + x = 0 ∧ x.val ≠ 0} := by
    rw [← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun x ↦ if h0 : x.1.val = 0 then Sum.inl ⟨x.1, x.2, h0⟩
          else Sum.inr ⟨x.1, x.2, h0⟩
        invFun := Sum.elim (fun a ↦ ⟨a.1, a.2.1⟩) (fun b ↦ ⟨b.1, b.2.1⟩)
        left_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun s ↦ by
          rcases s with a | b <;> dsimp only <;> split_ifs with h
          · rfl
          · exact absurd a.2.2 h
          · exact absurd h b.2.2
          · rfl }
  have h0_card : Fintype.card {x : Fin c // x + x = 0 ∧ x.val = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne c)⟩, zero_add 0, rfl⟩,
      fun y ↦ Subtype.ext (Fin.ext y.2.2)⟩
  rw [card_fin_add_self_eq_zero, h0_card] at hsplit
  split_ifs at hsplit ⊢ <;> omega

private lemma card_fin_ne_zero (c : ℕ) [NeZero c] :
    Fintype.card {x : Fin c // x.val ≠ 0} = c - 1 := by
  have hsplit : Fintype.card (Fin c) =
      Fintype.card {x : Fin c // x.val = 0} + Fintype.card {x : Fin c // x.val ≠ 0} := by
    rw [← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun x ↦ if h0 : x.val = 0 then Sum.inl ⟨x, h0⟩ else Sum.inr ⟨x, h0⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
        right_inv := fun s ↦ by
          rcases s with a | b <;> dsimp only <;> split_ifs with h
          · rfl
          · exact absurd a.2 h
          · exact absurd h b.2
          · rfl }
  have h0_card : Fintype.card {x : Fin c // x.val = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne c)⟩, rfl⟩,
      fun y ↦ Subtype.ext (Fin.ext y.2)⟩
  rw [Fintype.card_fin, h0_card] at hsplit; omega

private lemma card_col_k2 (c : ℕ) [NeZero c] (π : Equiv.Perm (Fin 2)) (hπ : π 0 = 1 ∧ π 1 = 0) :
    Fintype.card {col : Fin 2 → Fin c // ∀ i, col (π i) + col i = 0} = c := by
  have heq : Fintype.card {col : Fin 2 → Fin c // ∀ i, col (π i) + col i = 0} =
      Fintype.card (Fin c) :=
    Fintype.card_congr
      { toFun := fun col ↦ col.1 0
        invFun := fun x ↦ ⟨![x, -x], fun i ↦ by fin_cases i <;> simp [hπ.1, hπ.2]⟩
        left_inv := fun col ↦ Subtype.ext (funext fun i ↦ by
          fin_cases i
          · rfl
          · have h0 := col.2 0; rw [hπ.1] at h0; exact (eq_neg_of_add_eq_zero_left h0).symm)
        right_inv := fun _ ↦ rfl }
  rw [heq, Fintype.card_fin]

private lemma card_col_k3_oneFixed (c : ℕ) [NeZero c] (π : Equiv.Perm (Fin 3))
    (hπ2 : π ^ 2 = 1) (hnotid : ¬∀ i, π i = i) (j : Fin 3) :
    Fintype.card {col : Fin 3 → Fin c // ∀ i, col (π i) + col i = 0} =
      c * (if Even c then 2 else 1) ∧
    Fintype.card {col : Fin 3 → Fin c // (∀ i, col (π i) + col i = 0) ∧ (col j).val ≠ 0} =
      if π j = j then c * (if Even c then 1 else 0)
      else (if Even c then 2 else 1) * (c - 1) := by
  have hex : ∃ f a b : Fin 3, f ≠ a ∧ f ≠ b ∧ a ≠ b ∧ π f = f ∧ π a = b ∧ π b = a := by
    revert π hπ2 hnotid; decide
  obtain ⟨f, a, b, hfa, hfb, hab, hpf, hpa, hpb⟩ := hex
  have huniv : ∀ f a b : Fin 3, f ≠ a → f ≠ b → a ≠ b → ∀ i : Fin 3, i = f ∨ i = a ∨ i = b := by
    decide
  constructor
  · have heq : Fintype.card {col : Fin 3 → Fin c // ∀ i, col (π i) + col i = 0} =
        Fintype.card (Fin c × {x : Fin c // x + x = 0}) :=
      Fintype.card_congr
        { toFun := fun col ↦ (col.1 a, ⟨col.1 f, by have h := col.2 f; rwa [hpf] at h⟩)
          invFun := fun ⟨x, y⟩ ↦
            ⟨fun i ↦ if i = f then y.1 else if i = a then x else -x, fun i ↦ by
              rcases huniv f a b hfa hfb hab i with rfl | rfl | hbi
              · simp [hpf, y.2]
              · simp [hpa, Ne.symm hfa, Ne.symm hfb, Ne.symm hab]
              · rw [hbi]; simp [hpb, Ne.symm hfa, Ne.symm hfb, Ne.symm hab]⟩
          left_inv := fun col ↦ Subtype.ext (funext fun i ↦ by
            rcases huniv f a b hfa hfb hab i with rfl | rfl | hbi
            · simp
            · simp [Ne.symm hfa]
            · rw [hbi]; simp only [Ne.symm hfb, Ne.symm hab, ↓reduceIte]
              have h := col.2 a; rw [hpa] at h; exact (eq_neg_of_add_eq_zero_left h).symm)
          right_inv := fun ⟨x, y⟩ ↦ Prod.ext (by simp [Ne.symm hfa]) (Subtype.ext (by simp)) }
    rw [heq, Fintype.card_prod, Fintype.card_fin, card_fin_add_self_eq_zero]
  · by_cases hj : π j = j
    · have hjf : j = f := by
        rcases huniv f a b hfa hfb hab j with rfl | rfl | hbj
        · rfl
        · rw [hpa] at hj; exact absurd hj.symm hab
        · rw [hbj, hpb] at hj; exact absurd hj hab
      subst hjf; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      have heq :
          Fintype.card
              {col : Fin 3 → Fin c // (∀ i, col (π i) + col i = 0) ∧ (col j).val ≠ 0} =
            Fintype.card (Fin c × {x : Fin c // x + x = 0 ∧ x.val ≠ 0}) :=
        Fintype.card_congr
          { toFun := fun col ↦ (col.1 a, ⟨col.1 j, by have h := col.2.1 j; rwa [hpf] at h, col.2.2⟩)
            invFun := fun ⟨x, y⟩ ↦
              ⟨fun i ↦ if i = j then y.1 else if i = a then x else -x,
                ⟨fun i ↦ by
                  rcases huniv j a b hfa hfb hab i with rfl | rfl | hbi
                  · simp [hpf, y.2.1]
                  · simp [hpa, Ne.symm hfa, Ne.symm hfb, Ne.symm hab]
                  · rw [hbi]; simp [hpb, Ne.symm hfa, Ne.symm hfb, Ne.symm hab], by simp [y.2.2]⟩⟩
            left_inv := fun col ↦ Subtype.ext (funext fun i ↦ by
              rcases huniv j a b hfa hfb hab i with rfl | rfl | hbi
              · simp
              · simp [Ne.symm hfa]
              · rw [hbi]; simp only [Ne.symm hfb, Ne.symm hab, ↓reduceIte]
                have h := col.2.1 a; rw [hpa] at h; exact (eq_neg_of_add_eq_zero_left h).symm)
            right_inv := fun ⟨x, y⟩ ↦ Prod.ext (by simp [Ne.symm hfa]) (Subtype.ext (by simp)) }
      rw [heq, Fintype.card_prod, Fintype.card_fin, card_fin_add_self_eq_zero_ne]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      have hj_cases : j = a ∨ j = b := by
        rcases huniv f a b hfa hfb hab j with rfl | rfl | hbj
        · exact absurd hpf hj
        · exact Or.inl rfl
        · exact Or.inr hbj
      have heq :
          Fintype.card
              {col : Fin 3 → Fin c // (∀ i, col (π i) + col i = 0) ∧ (col j).val ≠ 0} =
            Fintype.card ({x : Fin c // x + x = 0} × {x : Fin c // x.val ≠ 0}) :=
        Fintype.card_congr
          { toFun := fun col ↦
              (⟨col.1 f, by have h := col.2.1 f; rwa [hpf] at h⟩,
               ⟨col.1 a, by
                 rcases hj_cases with rfl | rfl
                 · exact col.2.2
                 · intro ha0; have hb := col.2.1 a; rw [hpa] at hb
                   have ha_eq : col.1 a = 0 := Fin.ext ha0
                   rw [ha_eq, add_zero] at hb; exact col.2.2 (congrArg Fin.val hb)⟩)
            invFun := fun ⟨y, x⟩ ↦
              ⟨fun i ↦ if i = f then y.1 else if i = a then x.1 else -x.1,
                ⟨fun i ↦ by
                  rcases huniv f a b hfa hfb hab i with rfl | rfl | hbi
                  · simp [hpf, y.2]
                  · simp [hpa, Ne.symm hfa, Ne.symm hfb, Ne.symm hab]
                  · rw [hbi]; simp [hpb, Ne.symm hfa, Ne.symm hfb, Ne.symm hab],
                 by
                  rcases hj_cases with rfl | rfl
                  · simp [Ne.symm hfa, x.2]
                  · simp only [Ne.symm hfb, Ne.symm hab, ↓reduceIte]
                    intro hneg; exact x.2 (congrArg Fin.val (neg_eq_zero.mp (Fin.ext hneg)))⟩⟩
            left_inv := fun col ↦ Subtype.ext (funext fun i ↦ by
              rcases huniv f a b hfa hfb hab i with rfl | rfl | hbi
              · simp
              · simp [Ne.symm hfa]
              · rw [hbi]; simp only [Ne.symm hfb, Ne.symm hab, ↓reduceIte]
                have h := col.2.1 a; rw [hpa] at h; exact (eq_neg_of_add_eq_zero_left h).symm)
            right_inv := fun ⟨y, x⟩ ↦
              Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp [Ne.symm hfa])) }
      rw [heq, Fintype.card_prod, card_fin_add_self_eq_zero, card_fin_ne_zero]

private lemma card_col_k4_noFixed (c : ℕ) [NeZero c] (π : Equiv.Perm (Fin 4))
    (hπ2 : π ^ 2 = 1) (hno : ∀ i, π i ≠ i) (j : Fin 4) :
    Fintype.card {col : Fin 4 → Fin c // ∀ i, col (π i) + col i = 0} = c ^ 2 ∧
      Fintype.card {col : Fin 4 → Fin c // (∀ i, col (π i) + col i = 0) ∧ (col j).val ≠ 0} =
        c * (c - 1) := by
  have hex : ∃ a : Fin 4, j ≠ a ∧ j ≠ π a ∧ π j ≠ a ∧ π j ≠ π a := by
    revert π j hπ2 hno; decide
  obtain ⟨a, hja, hjpa, hpja, hpjpa⟩ := hex
  have hpj : π j ≠ j := hno j; have hpa : π a ≠ a := hno a
  have hpp : ∀ i, π (π i) = i := fun i ↦ by
    have h := hπ2; rw [sq] at h; exact DFunLike.congr_fun h i
  have huniv : ∀ i : Fin 4, i = j ∨ i = π j ∨ i = a ∨ i = π a := by
    revert π j a hπ2 hno hja hjpa hpja hpjpa; decide
  constructor
  · have heq : Fintype.card {col : Fin 4 → Fin c // ∀ i, col (π i) + col i = 0} =
        Fintype.card (Fin c × Fin c) :=
      Fintype.card_congr
        { toFun := fun col ↦ (col.1 j, col.1 a)
          invFun := fun ⟨x, y⟩ ↦
            ⟨fun i ↦ if i = j then x else if i = π j then -x else if i = a then y else -y,
             fun i ↦ by
              rcases huniv i with h | h | h | h <;> rw [h]
              · simp [hpj]
              · simp [hpp j, hpj]
              · simp [Ne.symm hja, Ne.symm hpja, Ne.symm hjpa, Ne.symm hpjpa, hpa]
              · simp [hpp a, Ne.symm hja, Ne.symm hpja, Ne.symm hjpa, Ne.symm hpjpa, hpa]⟩
          left_inv := fun col ↦ Subtype.ext (funext fun i ↦ by
            rcases huniv i with h | h | h | h <;> rw [h]
            · simp
            · simp only [hpj, ↓reduceIte]; exact (eq_neg_of_add_eq_zero_left (col.2 j)).symm
            · simp [Ne.symm hja, Ne.symm hpja]
            · simp only [Ne.symm hjpa, Ne.symm hpjpa, hpa, ↓reduceIte]
              exact (eq_neg_of_add_eq_zero_left (col.2 a)).symm)
          right_inv := fun ⟨x, y⟩ ↦ Prod.ext (by simp) (by simp [Ne.symm hja, Ne.symm hpja]) }
    rw [heq, Fintype.card_prod, Fintype.card_fin, sq]
  · have heq :
        Fintype.card
            {col : Fin 4 → Fin c // (∀ i, col (π i) + col i = 0) ∧ (col j).val ≠ 0} =
          Fintype.card ({x : Fin c // x.val ≠ 0} × Fin c) :=
      Fintype.card_congr
        { toFun := fun col ↦ (⟨col.1 j, col.2.2⟩, col.1 a)
          invFun := fun ⟨x, y⟩ ↦
            ⟨fun i ↦ if i = j then x.1 else if i = π j then -x.1 else if i = a then y else -y,
             ⟨fun i ↦ by
              rcases huniv i with h | h | h | h <;> rw [h]
              · simp [hpj]
              · simp [hpp j, hpj]
              · simp [Ne.symm hja, Ne.symm hpja, Ne.symm hjpa, Ne.symm hpjpa, hpa]
              · simp [hpp a, Ne.symm hja, Ne.symm hpja, Ne.symm hjpa, Ne.symm hpjpa, hpa],
              by simp [x.2]⟩⟩
          left_inv := fun col ↦ Subtype.ext (funext fun i ↦ by
            rcases huniv i with h | h | h | h <;> rw [h]
            · simp
            · simp only [hpj, ↓reduceIte]; exact (eq_neg_of_add_eq_zero_left (col.2.1 j)).symm
            · simp [Ne.symm hja, Ne.symm hpja]
            · simp only [Ne.symm hjpa, Ne.symm hpjpa, hpa, ↓reduceIte]
              exact (eq_neg_of_add_eq_zero_left (col.2.1 a)).symm)
          right_inv := fun ⟨x, y⟩ ↦
            Prod.ext (Subtype.ext (by simp)) (by simp [Ne.symm hja, Ne.symm hpja]) }
    rw [heq, Fintype.card_prod, card_fin_ne_zero, Fintype.card_fin, mul_comm]

private lemma kernelSum_eq_sum_perm (c k : ℕ) [NeZero c]
    (P : Equiv.Perm (Fin k) → Fin k × Fin k → Prop) [∀ π p, Decidable (P π p)]
    (R : ∀ {m : ℕ}, ColoredPerm c m → Fin m × Fin m → Prop)
    [∀ {m} (σ : ColoredPerm c m) (p : Fin m × Fin m), Decidable (R σ p)]
    (hPR : ∀ (σ : ColoredPerm c k) (p : Fin k × Fin k),
      (IsColoredInvolution σ ∧ p.1 < p.2 ∧
        ({p.1, p.2, σ.perm p.1, σ.perm p.2} : Finset (Fin k)) = Finset.univ ∧ R σ p) ↔
      P σ.perm p ∧ (∀ i, σ.col (σ.perm i) + σ.col i = 0) ∧ R σ p) :
    kernelSum c k R =
      ∑ x ∈ Finset.univ.filter (fun x : Equiv.Perm (Fin k) × (Fin k × Fin k) ↦ P x.1 x.2),
        Fintype.card {col : Fin k → Fin c //
          (∀ i, col (x.1 i) + col i = 0) ∧ R ⟨x.1, col⟩ x.2} := by
  rw [kernelSum, ← Fintype.card_coe]
  let SBase := Finset.univ.filter (fun x : Equiv.Perm (Fin k) × (Fin k × Fin k) ↦ P x.1 x.2)
  have heq :
      Fintype.card (Finset.univ.filter fun y : ColoredPerm c k × (Fin k × Fin k) ↦
        IsColoredInvolution y.1 ∧ y.2.1 < y.2.2 ∧
          ({y.2.1, y.2.2, y.1.perm y.2.1, y.1.perm y.2.2} : Finset (Fin k)) = Finset.univ ∧
          R y.1 y.2) =
      Fintype.card (Σ x : SBase, {col : Fin k → Fin c //
        (∀ i, col (x.1.1 i) + col i = 0) ∧ R ⟨x.1.1, col⟩ x.1.2}) :=
    Fintype.card_congr
      { toFun := fun y ↦
          have hy := (hPR y.1.1 y.1.2).mp (Finset.mem_filter.mp y.2).2
          ⟨⟨(y.1.1.perm, y.1.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1⟩⟩,
           ⟨y.1.1.col, hy.2⟩⟩
        invFun := fun ⟨x, col⟩ ↦
          ⟨(⟨x.1.1, col.1⟩, x.1.2),
           Finset.mem_filter.mpr ⟨Finset.mem_univ _,
             (hPR ⟨x.1.1, col.1⟩ x.1.2).mpr ⟨(Finset.mem_filter.mp x.2).2, col.2⟩⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, Fintype.card_sigma]
  exact Finset.sum_attach SBase fun x ↦
    Fintype.card {col : Fin k → Fin c // (∀ i, col (x.1 i) + col i = 0) ∧ R ⟨x.1, col⟩ x.2}

private lemma kernelSum_eq_card_mul (c k : ℕ) [NeZero c]
    (P : Equiv.Perm (Fin k) → Fin k × Fin k → Prop) [∀ π p, Decidable (P π p)]
    (R : ∀ {m : ℕ}, ColoredPerm c m → Fin m × Fin m → Prop)
    [∀ {m} (σ : ColoredPerm c m) (p : Fin m × Fin m), Decidable (R σ p)]
    (hPR : ∀ (σ : ColoredPerm c k) (p : Fin k × Fin k),
      (IsColoredInvolution σ ∧ p.1 < p.2 ∧
        ({p.1, p.2, σ.perm p.1, σ.perm p.2} : Finset (Fin k)) = Finset.univ ∧ R σ p) ↔
      P σ.perm p ∧ (∀ i, σ.col (σ.perm i) + σ.col i = 0) ∧ R σ p)
    (m val : ℕ)
    (hcard : (Finset.univ.filter fun x : Equiv.Perm (Fin k) × (Fin k × Fin k) ↦ P x.1 x.2).card = m)
    (hfib : ∀ x ∈ Finset.univ.filter (fun x : Equiv.Perm (Fin k) × (Fin k × Fin k) ↦ P x.1 x.2),
      Fintype.card {col : Fin k → Fin c //
        (∀ i, col (x.1 i) + col i = 0) ∧ R ⟨x.1, col⟩ x.2} = val) :
    kernelSum c k R = m * val := by
  rw [kernelSum_eq_sum_perm c k P R hPR, Finset.sum_congr rfl hfib, Finset.sum_const, hcard,
    smul_eq_mul]

/-- Closed form for the underlying-inversion sum
$A = \sum_{\sigma \in I_{c,n}} \mathrm{inv}(|\sigma|)$. -/
theorem totalInvolutionUnderlyingInv_eq (c n : ℕ) [NeZero c] :
    totalInvolutionUnderlyingInv c n =
      c * n.choose 2 * coloredInvolutionCount c (n - 2) +
        2 * c * (if Even c then 2 else 1) * n.choose 3 * coloredInvolutionCount c (n - 3) +
        6 * c ^ 2 * n.choose 4 * coloredInvolutionCount c (n - 4) := by
  let Q : ∀ {m : ℕ}, ColoredPerm c m → Fin m × Fin m → Prop := fun σ p ↦ σ.perm p.2 < σ.perm p.1
  have hA : totalInvolutionUnderlyingInv c n =
      ∑ σ ∈ coloredInvolutions c n,
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ Q σ p).card := by
    rw [totalInvolutionUnderlyingInv_def]; exact Finset.sum_congr rfl fun σ _ ↦ invCount_def σ.perm
  rw [hA, sum_filter_pairs_eq c n Q (fun S hk σ u v ↦ by
    let eIn := S.orderIsoOfFin hk
    change σ.1.perm (eIn v).1 < σ.1.perm (eIn u).1 ↔
      (splitOnSetEquiv c S hk σ).1.1.perm v < (splitOnSetEquiv c S hk σ).1.1.perm u
    rw [← splitOnSetEquiv_fst_perm c S hk σ v, ← splitOnSetEquiv_fst_perm c S hk σ u,
      Subtype.coe_lt_coe, eIn.strictMono.lt_iff_lt])]
  let P (k : ℕ) (π : Equiv.Perm (Fin k)) (p : Fin k × Fin k) : Prop :=
    π ^ 2 = 1 ∧ p.1 < p.2 ∧ ({p.1, p.2, π p.1, π p.2} : Finset (Fin k)) = Finset.univ ∧
      π p.2 < π p.1
  have hk2 : kernelSum c 2 Q = 1 * c :=
    kernelSum_eq_card_mul c 2 (P 2) Q
      (fun σ p ↦ by simp only [P, Q, isColoredInvolution_iff]; tauto) 1 c (by decide) fun x hx ↦ by
      have hxP := (Finset.mem_filter.mp hx).2
      have hπ : x.1 0 = 1 ∧ x.1 1 = 0 := by have := hxP; revert x this; decide
      exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_iff_left hxP.2.2.2)).trans
        (card_col_k2 c x.1 hπ)
  have hk3 : kernelSum c 3 Q = 2 * (c * (if Even c then 2 else 1)) :=
    kernelSum_eq_card_mul c 3 (P 3) Q
      (fun σ p ↦ by simp only [P, Q, isColoredInvolution_iff]; tauto) 2 _ (by decide) fun x hx ↦ by
      have hxP := (Finset.mem_filter.mp hx).2
      have hnotid : ¬∀ i, x.1 i = i := by have := hxP; revert x this; decide
      exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_iff_left hxP.2.2.2)).trans
        (card_col_k3_oneFixed c x.1 hxP.1 hnotid 0).1
  have hk4 : kernelSum c 4 Q = 6 * c ^ 2 :=
    kernelSum_eq_card_mul c 4 (P 4) Q
      (fun σ p ↦ by simp only [P, Q, isColoredInvolution_iff]; tauto) 6 (c ^ 2) (by decide)
      fun x hx ↦ by
      have hxP := (Finset.mem_filter.mp hx).2
      have hno : ∀ i, x.1 i ≠ i := by have := hxP; revert x this; decide
      exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_iff_left hxP.2.2.2)).trans
        (card_col_k4_noFixed c x.1 hxP.1 hno 0).1
  rw [hk2, hk3, hk4]; ring

/-- Closed form for the nonzero-color coinversion count
$C = \sum_{\sigma \in I_{c,n}} |\{(i, j) : i < j,\, \sigma_i < \sigma_j,\, c_j \ne 0\}|$. -/
theorem totalInvolutionCoinvColor_eq (c n : ℕ) [NeZero c] :
    totalInvolutionCoinvColor c n =
      (if Even c then 2 else 0) * n.choose 2 * coloredInvolutionCount c (n - 2) +
        ((if Even c then 4 else 2) * (c - 1) + (if Even c then 2 else 0) * c) *
          n.choose 3 * coloredInvolutionCount c (n - 3) +
        6 * c * (c - 1) * n.choose 4 * coloredInvolutionCount c (n - 4) := by
  let Q : ∀ {m : ℕ}, ColoredPerm c m → Fin m × Fin m → Prop :=
    fun σ p ↦ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0
  rw [totalInvolutionCoinvColor_def, sum_filter_pairs_eq c n Q (fun S hk σ u v ↦ by
    let eIn := S.orderIsoOfFin hk
    change σ.1.perm (eIn u).1 < σ.1.perm (eIn v).1 ∧ (σ.1.col (eIn v).1).val ≠ 0 ↔
      (splitOnSetEquiv c S hk σ).1.1.perm u < (splitOnSetEquiv c S hk σ).1.1.perm v ∧
        ((splitOnSetEquiv c S hk σ).1.1.col v).val ≠ 0
    rw [← splitOnSetEquiv_fst_perm c S hk σ u, ← splitOnSetEquiv_fst_perm c S hk σ v,
      splitOnSetEquiv_fst_col c S hk σ v, Subtype.coe_lt_coe, eIn.strictMono.lt_iff_lt])]
  let P (k : ℕ) (π : Equiv.Perm (Fin k)) (p : Fin k × Fin k) : Prop :=
    π ^ 2 = 1 ∧ p.1 < p.2 ∧ ({p.1, p.2, π p.1, π p.2} : Finset (Fin k)) = Finset.univ ∧
      π p.1 < π p.2
  have hk2 : kernelSum c 2 Q = 1 * (if Even c then 2 else 0) :=
    kernelSum_eq_card_mul c 2 (P 2) Q
      (fun σ p ↦ by simp only [P, Q, isColoredInvolution_iff]; tauto) 1 _ (by decide) fun x hx ↦ by
      have hxP := (Finset.mem_filter.mp hx).2
      have hfix : x.1 = 1 ∧ x.2 = (0, 1) := by have := hxP; revert x this; decide
      have heq : Fintype.card {col : Fin 2 → Fin c //
          (∀ i, col (x.1 i) + col i = 0) ∧ x.1 x.2.1 < x.1 x.2.2 ∧ (col x.2.2).val ≠ 0} =
          Fintype.card ({a : Fin c // a + a = 0} × {b : Fin c // b + b = 0 ∧ b.val ≠ 0}) :=
        Fintype.card_congr
          { toFun := fun col ↦
              (⟨col.1 0, by
                have h := col.2.1 0; simp only [hfix.1, Equiv.Perm.one_apply] at h; exact h⟩,
               ⟨col.1 1, by
                have h := col.2.1 1; simp only [hfix.1, Equiv.Perm.one_apply] at h; exact h,
                by have hc := col.2.2.2; simp only [hfix.2] at hc; exact hc⟩)
            invFun := fun ⟨a, b⟩ ↦
              ⟨![a.1, b.1],
               ⟨fun i ↦ by fin_cases i <;> simp [hfix.1, a.2, b.2.1],
                hxP.2.2.2, by rw [hfix.2]; simp [b.2.2]⟩⟩
            left_inv := fun col ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
            right_inv := fun ⟨a, b⟩ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
      rw [heq, Fintype.card_prod, card_fin_add_self_eq_zero, card_fin_add_self_eq_zero_ne]
      split_ifs <;> rfl
  have hk3 : kernelSum c 3 Q =
      (if Even c then 4 else 2) * (c - 1) + (if Even c then 2 else 0) * c := by
    rw [kernelSum_eq_sum_perm c 3 (P 3) Q
      (fun σ p ↦ by simp only [P, Q, isColoredInvolution_iff]; tauto)]
    let S3 := Finset.univ.filter fun x : Equiv.Perm (Fin 3) × (Fin 3 × Fin 3) ↦ P 3 x.1 x.2
    rw [← Finset.sum_filter_add_sum_filter_not S3 (fun x ↦ x.1 x.2.2 = x.2.2)]
    have hcard1 : (S3.filter fun x ↦ x.1 x.2.2 = x.2.2).card = 2 := by decide
    have hcard2 : (S3.filter fun x ↦ ¬x.1 x.2.2 = x.2.2).card = 2 := by decide
    have hfib1 : ∀ x ∈ S3.filter (fun x ↦ x.1 x.2.2 = x.2.2),
        Fintype.card {col : Fin 3 → Fin c //
          (∀ i, col (x.1 i) + col i = 0) ∧ x.1 x.2.1 < x.1 x.2.2 ∧ (col x.2.2).val ≠ 0} =
          c * (if Even c then 1 else 0) := fun x hx ↦ by
      have hx' := Finset.mem_filter.mp hx; have hxP := (Finset.mem_filter.mp hx'.1).2
      have hnotid : ¬∀ i, x.1 i = i := by have := hxP; revert x this; decide
      have heq : Fintype.card {col : Fin 3 → Fin c //
          (∀ i, col (x.1 i) + col i = 0) ∧ x.1 x.2.1 < x.1 x.2.2 ∧ (col x.2.2).val ≠ 0} =
          Fintype.card {col : Fin 3 → Fin c //
            (∀ i, col (x.1 i) + col i = 0) ∧ (col x.2.2).val ≠ 0} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
          ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hxP.2.2.2, h.2⟩⟩)
      rw [heq, (card_col_k3_oneFixed c x.1 hxP.1 hnotid x.2.2).2,
        ite_eq_left_iff.mpr fun h ↦ absurd hx'.2 h]
    have hfib2 : ∀ x ∈ S3.filter (fun x ↦ ¬x.1 x.2.2 = x.2.2),
        Fintype.card {col : Fin 3 → Fin c //
          (∀ i, col (x.1 i) + col i = 0) ∧ x.1 x.2.1 < x.1 x.2.2 ∧ (col x.2.2).val ≠ 0} =
          (if Even c then 2 else 1) * (c - 1) := fun x hx ↦ by
      have hx' := Finset.mem_filter.mp hx; have hxP := (Finset.mem_filter.mp hx'.1).2
      have hnotid : ¬∀ i, x.1 i = i := by have := hxP; revert x this; decide
      have heq : Fintype.card {col : Fin 3 → Fin c //
          (∀ i, col (x.1 i) + col i = 0) ∧ x.1 x.2.1 < x.1 x.2.2 ∧ (col x.2.2).val ≠ 0} =
          Fintype.card {col : Fin 3 → Fin c //
            (∀ i, col (x.1 i) + col i = 0) ∧ (col x.2.2).val ≠ 0} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
          ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hxP.2.2.2, h.2⟩⟩)
      rw [heq, (card_col_k3_oneFixed c x.1 hxP.1 hnotid x.2.2).2,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx'.2]
    rw [Finset.sum_congr rfl hfib1, Finset.sum_congr rfl hfib2, Finset.sum_const,
      Finset.sum_const, hcard1, hcard2, smul_eq_mul, smul_eq_mul, add_comm]; split_ifs <;> ring
  have hk4 : kernelSum c 4 Q = 6 * (c * (c - 1)) :=
    kernelSum_eq_card_mul c 4 (P 4) Q
      (fun σ p ↦ by simp only [P, Q, isColoredInvolution_iff]; tauto) 6 _ (by decide) fun x hx ↦ by
      have hxP := (Finset.mem_filter.mp hx).2
      have hno : ∀ i, x.1 i ≠ i := by have := hxP; revert x this; decide
      have heq : Fintype.card {col : Fin 4 → Fin c //
          (∀ i, col (x.1 i) + col i = 0) ∧ x.1 x.2.1 < x.1 x.2.2 ∧ (col x.2.2).val ≠ 0} =
          Fintype.card {col : Fin 4 → Fin c //
            (∀ i, col (x.1 i) + col i = 0) ∧ (col x.2.2).val ≠ 0} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
          ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hxP.2.2.2, h.2⟩⟩)
      rw [heq, (card_col_k4_noFixed c x.1 hxP.1 hno x.2.2).2]
  rw [hk2, hk3, hk4]; ring

end ColorCountingAndAC

section ColorSumAndMainTheorems

private lemma sum_col_k1 (c : ℕ) [NeZero c] :
    (∑ τ ∈ coloredInvolutions c 1, (τ.col 0).val) = if Even c then c / 2 else 0 := by
  rw [coloredInvolutions_def, Finset.sum_filter]
  have heq : (∑ τ : ColoredPerm c 1, if IsColoredInvolution τ then (τ.col 0).val else 0) =
      ∑ x : Fin c, if x + x = 0 then x.val else 0 := by
    refine Fintype.sum_bijective (fun τ : ColoredPerm c 1 ↦ τ.col 0)
      ⟨fun a b h ↦ ColoredPerm.ext (Subsingleton.elim a.perm b.perm)
        (funext fun i ↦ by fin_cases i; exact h),
       fun x ↦ ⟨⟨1, fun _ ↦ x⟩, rfl⟩⟩ _ _ fun τ ↦ ?_
    have hp : τ.perm ^ 2 = 1 := Subsingleton.elim (τ.perm ^ 2) 1
    have hp0 : τ.perm 0 = 0 := Subsingleton.elim (τ.perm 0) 0
    have hc : (∀ i : Fin 1, τ.col (τ.perm i) + τ.col i = 0) ↔ τ.col 0 + τ.col 0 = 0 :=
      ⟨fun h ↦ by have h0 := h 0; rwa [hp0] at h0,
       fun h i ↦ by fin_cases i; simp only [Fin.zero_eta]; rwa [hp0]⟩
    simp only [isColoredInvolution_iff, hp, true_and, hc]
  rw [heq]
  by_cases hc : Even c
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    obtain ⟨m, hm⟩ := hc
    have hm_pos : 0 < m := by have := NeZero.ne c; omega
    let x0 : Fin c := ⟨0, by omega⟩
    let xm : Fin c := ⟨m, by omega⟩
    have hxne : x0 ≠ xm := by intro h; have := congrArg Fin.val h; simp [x0, xm] at this; omega
    have hsum : (∑ x : Fin c, if x + x = 0 then x.val else 0) =
        ∑ x ∈ ({x0, xm} : Finset (Fin c)), if x + x = 0 then x.val else 0 := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      rw [ite_eq_right_iff]; intro hxx
      rcases (fin_add_self_eq_zero_iff x).mp hxx with h0 | ⟨_, hhalf⟩
      · exact absurd (Finset.mem_insert.mpr (Or.inl (Fin.ext h0))) hx
      · exact absurd (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          (Fin.ext (by simp [xm]; omega))))) hx
    rw [hsum, Finset.sum_pair hxne]
    have hxm : xm + xm = 0 :=
      (fin_add_self_eq_zero_iff xm).mpr (Or.inr ⟨⟨m, hm⟩, by simp [xm]; omega⟩)
    simp [x0, xm, hxm]; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with hxx
    · rcases (fin_add_self_eq_zero_iff x).mp hxx with h0 | ⟨he, _⟩
      · exact h0
      · exact absurd he hc
    · rfl

private lemma perm_eq_swap_of_fin2 {π : Equiv.Perm (Fin 2)} (hsq : π ^ 2 = 1) (hn : π 0 ≠ 0) :
    π = Equiv.swap 0 1 := by
  revert π hsq hn; decide

private lemma sum_col_k2_swap (c : ℕ) [NeZero c] :
    (∑ τ ∈ (coloredInvolutions c 2).filter (fun τ ↦ τ.perm 0 ≠ 0),
      ((τ.col 0).val + (τ.col 1).val)) = c * (c - 1) := by
  rw [coloredInvolutions_def, Finset.filter_filter, Finset.sum_filter]
  have heq :
      (∑ τ : ColoredPerm c 2,
        if IsColoredInvolution τ ∧ τ.perm 0 ≠ 0 then (τ.col 0).val + (τ.col 1).val else 0) =
      ∑ x : Fin c, if x.val = 0 then 0 else c := by
    let S := Finset.univ.filter fun τ : ColoredPerm c 2 ↦ IsColoredInvolution τ ∧ τ.perm 0 ≠ 0
    rw [← Finset.sum_filter]
    have hbij : Set.BijOn (fun τ : ColoredPerm c 2 ↦ τ.col 0) (S : Set (ColoredPerm c 2))
        (Set.univ : Set (Fin c)) := by
      refine ⟨fun _ _ ↦ trivial, fun τ₁ h₁ τ₂ h₂ hcol ↦ ?_, fun x _ ↦ ?_⟩
      · have h₁' := (Finset.mem_filter.mp h₁).2
        have h₂' := (Finset.mem_filter.mp h₂).2
        have hp1 : τ₁.perm = Equiv.swap 0 1 :=
          perm_eq_swap_of_fin2 h₁'.1.perm_sq_eq_one h₁'.2
        have hp2 : τ₂.perm = Equiv.swap 0 1 :=
          perm_eq_swap_of_fin2 h₂'.1.perm_sq_eq_one h₂'.2
        refine ColoredPerm.ext (hp1.trans hp2.symm) (funext fun i ↦ ?_)
        fin_cases i
        · exact hcol
        · simp only [Fin.mk_one]
          have hc1 := h₁'.1.col_add_col_perm 0; rw [hp1, Equiv.swap_apply_left] at hc1
          have hc2 := h₂'.1.col_add_col_perm 0; rw [hp2, Equiv.swap_apply_left] at hc2
          rw [eq_neg_of_add_eq_zero_left hc1, eq_neg_of_add_eq_zero_left hc2]
          exact congrArg Neg.neg hcol
      · have hne01 : Equiv.swap (0 : Fin 2) 1 0 ≠ 0 := by decide
        refine ⟨⟨Equiv.swap 0 1, ![x, -x]⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_, hne01⟩), rfl⟩
        rw [isColoredInvolution_iff]; dsimp only
        refine ⟨by decide, fun i ↦ by fin_cases i <;> simp⟩
    refine Finset.sum_bij (fun τ _ ↦ τ.col 0) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ hbij.2.1 ha hb h)
      (fun x _ ↦ let ⟨τ, hτ, hx⟩ := hbij.2.2 (Set.mem_univ x); ⟨τ, hτ, hx⟩) fun τ hτ ↦ ?_
    have hτ' := (Finset.mem_filter.mp hτ).2
    have hp : τ.perm = Equiv.swap 0 1 := perm_eq_swap_of_fin2 hτ'.1.perm_sq_eq_one hτ'.2
    have h01 : τ.perm 0 = 1 := by simp [hp]
    rcases hτ'.1.col_add_col_eq_zero_or_eq_card h01 with h0 | hc
    · have hx0 : (τ.col 0).val = 0 := by omega
      simp only [hx0, ↓reduceIte]; rw [hx0] at h0; exact h0
    · have hxne : (τ.col 0).val ≠ 0 := by
        intro hx0; have := (τ.col 1).isLt; have := NeZero.ne c; omega
      simp [hxne, hc]
  rw [heq, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, mul_comm]
  congr 1
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)).trans (card_fin_ne_zero c)

/-- Closed form for the color-sum contribution $B = \sum_{\sigma \in I_{c,n}} \mathrm{col}(\sigma)$.
-/
theorem totalInvolutionColorSum_eq (c n : ℕ) [NeZero c] :
    totalInvolutionColorSum c n =
      (if Even c then n * (c / 2) else 0) * coloredInvolutionCount c (n - 1) +
        c * (c - 1) * n.choose 2 * coloredInvolutionCount c (n - 2) := by
  rw [totalInvolutionColorSum_def]
  simp_rw [ColoredPerm.colorSum_def]
  rw [Finset.sum_comm]
  have hsplit : ∀ i : Fin n,
      (∑ σ ∈ coloredInvolutions c n, (σ.col i).val) =
        (∑ σ ∈ (coloredInvolutions c n).filter (fun σ ↦ σ.perm i = i), (σ.col i).val) +
          (∑ σ ∈ (coloredInvolutions c n).filter (fun σ ↦ ¬σ.perm i = i), (σ.col i).val) :=
    fun i ↦ (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · have hfix_i : ∀ i : Fin n,
        (∑ σ ∈ (coloredInvolutions c n).filter (fun σ ↦ σ.perm i = i), (σ.col i).val) =
          (if Even c then c / 2 else 0) * coloredInvolutionCount c (n - 1) := by
      intro i
      let Si : Finset (Fin n) := {i}
      have hSi : Si.card = 1 := Finset.card_singleton i
      let eIn := Si.orderIsoOfFin hSi
      have hi0 : (eIn 0).1 = i := Finset.mem_singleton.mp (eIn 0).2
      rw [← sum_col_k1 c, coloredInvolutionCount_def, Finset.card_eq_sum_ones, Finset.sum_mul_sum,
        ← Finset.sum_product']
      refine Finset.sum_bij
        (fun σ hσ ↦
          let hσ' := (Finset.mem_filter.mp hσ).2
          let sp := splitOnSetEquiv c Si hSi ⟨σ, (mem_coloredInvolutions_iff σ).mp
            (Finset.mem_filter.mp hσ).1, fun x hx ↦ by
              rw [Finset.mem_singleton.mp hx]; exact Finset.mem_singleton.mpr hσ'⟩
          (sp.1.1, sp.2.1))
        (fun σ hσ ↦ Finset.mem_product.mpr
          ⟨(mem_coloredInvolutions_iff _).mpr (splitOnSetEquiv c Si hSi _).1.2,
           (mem_coloredInvolutions_iff _).mpr (splitOnSetEquiv c Si hSi _).2.2⟩)
        (fun a ha b hb h ↦ by
          have heq := (splitOnSetEquiv c Si hSi).injective
            (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
          exact congrArg Subtype.val heq)
        (fun ⟨τ₁, τ₂⟩ hτ ↦ by
          have hτ' := Finset.mem_product.mp hτ
          let σ := (splitOnSetEquiv c Si hSi).symm
            (⟨τ₁, (mem_coloredInvolutions_iff τ₁).mp hτ'.1⟩,
             ⟨τ₂, (mem_coloredInvolutions_iff τ₂).mp hτ'.2⟩)
          have hmem : σ.1 ∈ (coloredInvolutions c n).filter (fun σ ↦ σ.perm i = i) :=
            Finset.mem_filter.mpr ⟨(mem_coloredInvolutions_iff σ.1).mpr σ.2.1,
              Finset.mem_singleton.mp (σ.2.2 i (Finset.mem_singleton_self i))⟩
          have hri := (splitOnSetEquiv c Si hSi).apply_symm_apply
            (⟨τ₁, (mem_coloredInvolutions_iff τ₁).mp hτ'.1⟩,
             ⟨τ₂, (mem_coloredInvolutions_iff τ₂).mp hτ'.2⟩)
          exact ⟨σ.1, hmem, Prod.ext (congrArg (fun p ↦ p.1.1) hri)
            (congrArg (fun p ↦ p.2.1) hri)⟩)
        (fun _ _ ↦ by
          dsimp only
          rw [splitOnSetEquiv_fst_col, hi0, mul_one])
    simp_rw [hfix_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    split_ifs <;> ring
  · let P2Set := Finset.univ.filter fun x : ColoredPerm c n × Fin n ↦
      IsColoredInvolution x.1 ∧ x.1.perm x.2 ≠ x.2
    have hLHS2 :
        (∑ i : Fin n, ∑ σ ∈ (coloredInvolutions c n).filter (fun σ ↦ ¬σ.perm i = i),
          (σ.col i).val) = ∑ x ∈ P2Set, (x.1.col x.2).val := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun (p : Σ _ : Fin n, ColoredPerm c n) _ ↦ (p.2, p.1))
        (fun p hp ↦ by
          simp only [Finset.mem_sigma, Finset.mem_filter, mem_coloredInvolutions_iff] at hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, hp.2.2⟩)
        (fun a _ b _ h ↦ by cases a; cases b; cases h; rfl)
        (fun x hx ↦ by
          have hx' := (Finset.mem_filter.mp hx).2
          exact ⟨⟨x.2, x.1⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_univ _,
             Finset.mem_filter.mpr ⟨(mem_coloredInvolutions_iff x.1).mpr hx'.1, hx'.2⟩⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hLHS2]
    let pairOf (x : ColoredPerm c n × Fin n) : Finset (Fin n) := {x.2, x.1.perm x.2}
    have hmap : ∀ x ∈ P2Set,
        pairOf x ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)) := by
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hx'.2.symm⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    have hfib2 : ∀ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
        (∑ x ∈ P2Set.filter fun x ↦ pairOf x = S, (x.1.col x.2).val) =
          c * (c - 1) * coloredInvolutionCount c (n - 2) := by
      intro S hS
      have hk : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
      let eIn := S.orderIsoOfFin hk
      let InvS := (coloredInvolutions c n).filter fun σ ↦
        (∀ z ∈ S, σ.perm z ∈ S) ∧ ∀ z ∈ S, σ.perm z ≠ z
      have hgroup :
          (∑ x ∈ P2Set.filter fun x ↦ pairOf x = S, (x.1.col x.2).val) =
            ∑ σ ∈ InvS, ((σ.col (eIn 0).1).val + (σ.col (eIn 1).1).val) := by
        have hS_eq : S = {(eIn 0).1, (eIn 1).1} := by
          ext z; constructor
          · intro hz
            obtain ⟨u, hu⟩ : ∃ u : Fin 2, (eIn u).1 = z :=
              ⟨eIn.symm ⟨z, hz⟩, congrArg Subtype.val (eIn.apply_symm_apply ⟨z, hz⟩)⟩
            rw [← hu]; fin_cases u <;> simp
          · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact (eIn _).2
        have he01 : (eIn 0).1 ≠ (eIn 1).1 := by
          intro h; have := eIn.injective (Subtype.ext h); simp at this
        have hinner : ∀ σ ∈ InvS,
            ((σ.col (eIn 0).1).val + (σ.col (eIn 1).1).val) =
              ∑ z ∈ S, (σ.col z).val := fun σ _ ↦ by
          conv_rhs => rw [hS_eq]
          rw [Finset.sum_pair he01]
        rw [Finset.sum_congr rfl hinner, Finset.sum_sigma']
        refine Finset.sum_bij (fun (x : ColoredPerm c n × Fin n) _ ↦ ⟨x.1, x.2⟩)
          (fun x hx ↦ ?_) (fun a _ b _ h ↦ by cases a; cases b; cases h; rfl)
          (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, InvS, P2Set,
            mem_coloredInvolutions_iff, pairOf] at hx ⊢
          rcases hx with ⟨⟨hinv, hnofix⟩, heqS⟩
          have hp2 : x.2 ∈ S := by rw [← heqS]; simp
          refine ⟨⟨hinv, fun z hz ↦ ?_, fun z hz ↦ ?_⟩, hp2⟩
          · rw [← heqS] at hz ⊢
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl (hinv.perm_apply_apply x.2)
          · rw [← heqS] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hnofix
            · rw [hinv.perm_apply_apply]; exact hnofix.symm
        · simp only [Finset.mem_sigma, Finset.mem_filter, InvS, mem_coloredInvolutions_iff] at hp
          rcases hp with ⟨⟨hinv, hmaps, hnofix⟩, hp2⟩
          have hp2' : p.1.perm p.2 ∈ S := hmaps p.2 hp2
          have hne : p.2 ≠ p.1.perm p.2 := (hnofix p.2 hp2).symm
          have hcard_sub : ({p.2, p.1.perm p.2} : Finset (Fin n)).card = S.card := by
            rw [Finset.card_pair hne, hk]
          refine ⟨(p.1, p.2), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hinv, hnofix p.2 hp2⟩, ?_⟩, rfl⟩
          exact Finset.eq_of_subset_of_card_le (fun w hw ↦ by
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · assumption
            · rwa [Finset.mem_singleton.mp hw']) hcard_sub.ge
      rw [hgroup, ← sum_col_k2_swap c, coloredInvolutionCount_def, Finset.card_eq_sum_ones,
        Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_bij
        (fun σ hσ ↦
          let hσ' := (Finset.mem_filter.mp hσ).2
          let sp := splitOnSetEquiv c S hk ⟨σ, (mem_coloredInvolutions_iff σ).mp
            (Finset.mem_filter.mp hσ).1, hσ'.1⟩
          (sp.1.1, sp.2.1))
        (fun σ hσ ↦ by
          have hσ' := (Finset.mem_filter.mp hσ).2
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨(mem_coloredInvolutions_iff _).mpr (splitOnSetEquiv c S hk _).1.2, fun h0 ↦ ?_⟩,
            (mem_coloredInvolutions_iff _).mpr (splitOnSetEquiv c S hk _).2.2⟩
          have hpu := splitOnSetEquiv_fst_perm c S hk
            ⟨σ, (mem_coloredInvolutions_iff σ).mp (Finset.mem_filter.mp hσ).1, hσ'.1⟩ 0
          rw [h0] at hpu
          exact hσ'.2 (eIn 0).1 (eIn 0).2 hpu.symm)
        (fun a ha b hb h ↦ by
          have heq := (splitOnSetEquiv c S hk).injective
            (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
          exact congrArg Subtype.val heq)
        (fun ⟨τ₁, τ₂⟩ hτ ↦ by
          have hτ' := Finset.mem_product.mp hτ
          have hτ₁ := Finset.mem_filter.mp hτ'.1
          let σ := (splitOnSetEquiv c S hk).symm
            (⟨τ₁, (mem_coloredInvolutions_iff τ₁).mp hτ₁.1⟩,
             ⟨τ₂, (mem_coloredInvolutions_iff τ₂).mp hτ'.2⟩)
          have hmem : σ.1 ∈ InvS := by
            refine Finset.mem_filter.mpr
              ⟨(mem_coloredInvolutions_iff σ.1).mpr σ.2.1, σ.2.2, ?_⟩
            intro z hz
            obtain ⟨u, hu⟩ : ∃ u : Fin 2, (eIn u).1 = z :=
              ⟨eIn.symm ⟨z, hz⟩, congrArg Subtype.val (eIn.apply_symm_apply ⟨z, hz⟩)⟩
            rw [← hu]; intro hfix
            have hpu := splitOnSetEquiv_fst_perm c S hk σ u
            rw [hfix] at hpu
            have hsp1 : (splitOnSetEquiv c S hk σ).1.1 = τ₁ :=
              congrArg (fun p ↦ p.1.1) ((splitOnSetEquiv c S hk).apply_symm_apply _)
            rw [hsp1] at hpu
            have hu_fix : τ₁.perm u = u := eIn.injective (Subtype.ext hpu)
            have h0_fix : τ₁.perm 0 = 0 := by
              fin_cases u
              · exact hu_fix
              · simp only [Fin.mk_one] at hu_fix
                have hsq := ((mem_coloredInvolutions_iff τ₁).mp hτ₁.1).perm_sq_eq_one
                have heq_sw : τ₁.perm = Equiv.swap 0 1 := by
                  by_contra hne
                  have h0 : τ₁.perm 0 = 0 := by
                    by_contra h0ne; exact hne (perm_eq_swap_of_fin2 hsq h0ne)
                  have hid : τ₁.perm = 1 := by
                    ext i; fin_cases i
                    · simp [h0]
                    · simp [hu_fix]
                  exact hτ₁.2 (by simp [hid])
                rw [heq_sw] at hu_fix
                have hsw1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
                rw [hsw1] at hu_fix; exact absurd hu_fix (by decide)
            exact hτ₁.2 h0_fix
          have hri := (splitOnSetEquiv c S hk).apply_symm_apply
            (⟨τ₁, (mem_coloredInvolutions_iff τ₁).mp hτ₁.1⟩,
             ⟨τ₂, (mem_coloredInvolutions_iff τ₂).mp hτ'.2⟩)
          exact ⟨σ.1, hmem, Prod.ext (congrArg (fun p ↦ p.1.1) hri)
            (congrArg (fun p ↦ p.2.1) hri)⟩)
        (fun _ _ ↦ by
          dsimp only
          rw [splitOnSetEquiv_fst_col, splitOnSetEquiv_fst_col, mul_one])
    rw [Finset.sum_congr rfl hfib2, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring

/-- Closed form for the total number of colored inversions $i_n^{(c)}$ in `ℕ`. -/
theorem totalInvolutionInv_eq_nat (c n : ℕ) [NeZero c] :
    totalInvolutionInv c n =
      (if Even c then n * (c / 2) else 0) * coloredInvolutionCount c (n - 1) +
        c * (c + (if Even c then 2 else 0)) * n.choose 2 * coloredInvolutionCount c (n - 2) +
        2 * c ^ 2 * (if Even c then 3 else 1) * n.choose 3 * coloredInvolutionCount c (n - 3) +
        6 * c ^ 3 * n.choose 4 * coloredInvolutionCount c (n - 4) := by
  rw [totalInvolutionInv_eq_decompose, totalInvolutionUnderlyingInv_eq,
    totalInvolutionColorSum_eq, totalInvolutionCoinvColor_eq]
  rcases c with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · split_ifs <;> simp <;> ring

/-- Total number of inversions in all classical involutions of size $n$ ($c = 1$):
$$i_n^{(1)} = \sum_{\sigma \in I_{1,n}} \mathrm{inv}(\sigma) =
\binom{n}{2} r_{n-2}^{(1)} + 2\binom{n}{3} r_{n-3}^{(1)} + 6\binom{n}{4} r_{n-4}^{(1)}.$$ -/
theorem totalInvolutionInv_one (n : ℕ) :
    (∑ σ ∈ coloredInvolutions 1 n, invCount σ.perm) =
      n.choose 2 * coloredInvolutionCount 1 (n - 2) +
        2 * n.choose 3 * coloredInvolutionCount 1 (n - 3) +
        6 * n.choose 4 * coloredInvolutionCount 1 (n - 4) := by
  have h1 : (∑ σ ∈ coloredInvolutions 1 n, invCount σ.perm) = totalInvolutionInv 1 n := by
    rw [totalInvolutionInv_def]; exact Finset.sum_congr rfl fun σ _ ↦ (coloredInv_one_left σ).symm
  rw [h1, totalInvolutionInv_eq_nat]
  have hnot_even : ¬Even (1 : ℕ) := by decide
  simp [hnot_even]

/-- Closed-form formula for the total number of colored inversions over all colored involutions
of size $n$ with $c \ge 1$ colors:
$$i_n^{(c)} = \frac{n c ((-1)^c + 1)}{4} r_{n-1}^{(c)} +
c (c + 1 + (-1)^c) \binom{n}{2} r_{n-2}^{(c)} +
2 c^2 ((-1)^c + 2) \binom{n}{3} r_{n-3}^{(c)} +
6 c^3 \binom{n}{4} r_{n-4}^{(c)}.$$ -/
theorem totalInvolutionInv_eq (c n : ℕ) [NeZero c] :
    (totalInvolutionInv c n : ℚ) =
      ((n : ℚ) * (c : ℚ) * ((-1 : ℚ) ^ c + 1) / 4) *
          (coloredInvolutionCount c (n - 1) : ℚ) +
        (c : ℚ) * ((c : ℚ) + 1 + (-1 : ℚ) ^ c) * (n.choose 2 : ℚ) *
          (coloredInvolutionCount c (n - 2) : ℚ) +
        2 * (c : ℚ) ^ 2 * ((-1 : ℚ) ^ c + 2) * (n.choose 3 : ℚ) *
          (coloredInvolutionCount c (n - 3) : ℚ) +
        6 * (c : ℚ) ^ 3 * (n.choose 4 : ℚ) *
          (coloredInvolutionCount c (n - 4) : ℚ) := by
  rw [totalInvolutionInv_eq_nat]; push_cast
  by_cases hc : Even c
  · have hpow : (-1 : ℚ) ^ c = 1 := hc.neg_one_pow
    simp only [hc, ↓reduceIte, hpow]
    obtain ⟨m, hm⟩ := hc
    have hdiv : ((c / 2 : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast (show c / 2 = m by omega)
    have hc_cast : (c : ℚ) = 2 * (m : ℚ) := by exact_mod_cast (show c = 2 * m by omega)
    rw [hdiv, hc_cast]; ring
  · have hpow : (-1 : ℚ) ^ c = -1 := (Nat.not_even_iff_odd.mp hc).neg_one_pow
    simp only [hc, ↓reduceIte, hpow]; ring

end ColorSumAndMainTheorems

section Table4Checks

/-- Verification of Table 4 rows $c = 1, 2, 3$ for $1 \le n \le 8$. -/
theorem table4_checks_c1_to_c3 :
    (totalInvolutionInv 1 1 = 0 ∧ totalInvolutionInv 1 2 = 1 ∧ totalInvolutionInv 1 3 = 5 ∧
      totalInvolutionInv 1 4 = 26 ∧ totalInvolutionInv 1 5 = 110 ∧ totalInvolutionInv 1 6 = 490 ∧
      totalInvolutionInv 1 7 = 2086 ∧ totalInvolutionInv 1 8 = 9240) ∧
    (totalInvolutionInv 2 1 = 1 ∧ totalInvolutionInv 2 2 = 12 ∧ totalInvolutionInv 2 3 = 90 ∧
      totalInvolutionInv 2 4 = 608 ∧ totalInvolutionInv 2 5 = 3900 ∧
      totalInvolutionInv 2 6 = 24912 ∧ totalInvolutionInv 2 7 = 159544 ∧
      totalInvolutionInv 2 8 = 1036800) ∧
    (totalInvolutionInv 3 1 = 0 ∧ totalInvolutionInv 3 2 = 9 ∧ totalInvolutionInv 3 3 = 45 ∧
      totalInvolutionInv 3 4 = 450 ∧ totalInvolutionInv 3 5 = 2430 ∧
      totalInvolutionInv 3 6 = 19530 ∧ totalInvolutionInv 3 7 = 117054 ∧
      totalInvolutionInv 3 8 = 904680) := by
  simp only [totalInvolutionInv_eq_nat, coloredInvolutionCount_eq_sum_nat, fixedColorCount_def,
    Nat.even_iff]; decide

/-- Check of Table 4 entries for small $n \le 3$ and $c \le 2$. -/
theorem table4_small_decide_checks :
    totalInvolutionInv 1 1 = 0 ∧ totalInvolutionInv 1 2 = 1 ∧ totalInvolutionInv 1 3 = 5 ∧
      totalInvolutionInv 2 1 = 1 ∧ totalInvolutionInv 2 2 = 12 ∧ totalInvolutionInv 2 3 = 90 := by
  rcases table4_checks_c1_to_c3 with ⟨⟨h11, h12, h13, _⟩, ⟨h21, h22, h23, _⟩, _⟩
  exact ⟨h11, h12, h13, h21, h22, h23⟩

/-- Verification of Table 4 rows $c = 4, 5, 6$ for $1 \le n \le 8$. -/
theorem table4_checks_c4_to_c6 :
    (totalInvolutionInv 4 1 = 2 ∧ totalInvolutionInv 4 2 = 32 ∧ totalInvolutionInv 4 3 = 288 ∧
      totalInvolutionInv 4 4 = 2560 ∧ totalInvolutionInv 4 5 = 20800 ∧
      totalInvolutionInv 4 6 = 175104 ∧ totalInvolutionInv 4 7 = 1455104 ∧
      totalInvolutionInv 4 8 = 12517376) ∧
    (totalInvolutionInv 5 1 = 0 ∧ totalInvolutionInv 5 2 = 25 ∧ totalInvolutionInv 5 3 = 125 ∧
      totalInvolutionInv 5 4 = 1850 ∧ totalInvolutionInv 5 5 = 10750 ∧
      totalInvolutionInv 5 6 = 123250 ∧ totalInvolutionInv 5 7 = 829150 ∧
      totalInvolutionInv 5 8 = 8911000) ∧
    (totalInvolutionInv 6 1 = 3 ∧ totalInvolutionInv 6 2 = 60 ∧ totalInvolutionInv 6 3 = 594 ∧
      totalInvolutionInv 6 4 = 6432 ∧ totalInvolutionInv 6 5 = 59700 ∧
      totalInvolutionInv 6 6 = 606096 ∧ totalInvolutionInv 6 7 = 5862360 ∧
      totalInvolutionInv 6 8 = 60569088) := by
  simp only [totalInvolutionInv_eq_nat, coloredInvolutionCount_eq_sum_nat, fixedColorCount_def,
    Nat.even_iff]; decide

/-- Verification of Table 4 rows $c = 7, 8, 9$ for $1 \le n \le 8$. -/
theorem table4_checks_c7_to_c9 :
    (totalInvolutionInv 7 1 = 0 ∧ totalInvolutionInv 7 2 = 49 ∧ totalInvolutionInv 7 3 = 245 ∧
      totalInvolutionInv 7 4 = 4802 ∧ totalInvolutionInv 7 5 = 28910 ∧
      totalInvolutionInv 7 6 = 429730 ∧ totalInvolutionInv 7 7 = 3065734 ∧
      totalInvolutionInv 7 8 = 42024360) ∧
    (totalInvolutionInv 8 1 = 4 ∧ totalInvolutionInv 8 2 = 96 ∧ totalInvolutionInv 8 3 = 1008 ∧
      totalInvolutionInv 8 4 = 12800 ∧ totalInvolutionInv 8 5 = 129600 ∧
      totalInvolutionInv 8 6 = 1525248 ∧ totalInvolutionInv 8 7 = 16344832 ∧
      totalInvolutionInv 8 8 = 194543616) ∧
    (totalInvolutionInv 9 1 = 0 ∧ totalInvolutionInv 9 2 = 81 ∧ totalInvolutionInv 9 3 = 405 ∧
      totalInvolutionInv 9 4 = 9882 ∧ totalInvolutionInv 9 5 = 60750 ∧
      totalInvolutionInv 9 6 = 1108890 ∧ totalInvolutionInv 9 7 = 8197686 ∧
      totalInvolutionInv 9 8 = 136465560) := by
  simp only [totalInvolutionInv_eq_nat, coloredInvolutionCount_eq_sum_nat, fixedColorCount_def,
    Nat.even_iff]; decide

end Table4Checks

end Papers.arxiv_2505_01550
