module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward E. Allen, Kyle Celano, Sarah K.
   Mason, "A new proof of an Eğecioğlu--Remmel inverse Kostka matrix problem via a
   Garsia--Milne involution involving Sym and NSym", arXiv:2511.18156v1,
   https://arxiv.org/abs/2511.18156v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18156.KInvKPsi
public import Papers.arxiv_2511_18156.KostkaNSym

/-!
# Symmetric Pair Sets and Bad-Cell Involution $\theta_{\lambda,\mu}$

Formalizes the pair sets $E_{\lambda,\mu}$ and $D_{\lambda,\mu}$ and the bad-cell involution
$\theta_{\lambda,\mu}$ (`alg:Bad-Involution`) from Section 5 of
Allen, Celano, and Mason (`arXiv:2511.18156v1`) under standard Lean axioms:

1. **Symmetric pair sets $E_{\lambda,\mu}$ and $D_{\lambda,\mu}$**: `pairSetSymBig`, `pairSetSym`,
   invariance and sign reversal of `psiPair` on $E_{\lambda,\mu}$ (`psiPair_mem_pairSetSymBig`,
   `psiPair_sgn_of_mem_pairSetSymBig`), SSYT characterization (`mem_pairSetSym_iff_ssyt`), the
   signed-sum setup (`eq_KinvK_sym_setup`), and diagonal uniqueness (`pairSetSym_self_eq_singleton`,
   `sum_sgn_pairSetSym_self`).
2. **Bad-cell involution $\theta_{\lambda,\mu}$ (`alg:Bad-Involution`)**: leftmost bad column and
   largest bad row selection (`minBadCol`, `maxBadRow`), shape/tableau/THC transitions
   (`thetaShape`, `thetaTab`, `thetaTHC`), the ambient involution `theta`, and proof that
   $\theta_{\lambda,\mu}$ is a sign-reversing involution on
   $E_{\lambda,\mu} \setminus D_{\lambda,\mu}$ (`theta_mem_sdiff`, `theta_involutive`, `theta_sgn`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_18156

open Finset

/-! ### Pair Sets $E_{\lambda,\mu}$, $D_{\lambda,\mu}$, Setup Equation, and Diagonal Uniqueness -/

section PairSetsSym

/-- The larger finite set $E_{\lambda,\mu}$ of common-shape pairs `(T, S)` where `T` is a tunnel
hook covering with nonnegative $\Delta$-entries and `dec(content(T)) = λ`, and `S` is an
immaculate tableau of shape `sh(T)` and content `μ`. -/
noncomputable def pairSetSymBig {n : ℕ} (lam mu : n.Partition) :
    Finset (WeightedTHCITPair n (partitionToComp mu).length) := by
  classical
  exact Finset.univ.filter fun p ↦
    (∀ i, 0 ≤ p.2.1.delta i) ∧ (decComp p.2.1.content).parts = lam.parts ∧
      p.2.2 ∈ itFinset p.1.1 (partitionToComp mu)

@[simp]
theorem mem_pairSetSymBig {n : ℕ} {lam mu : n.Partition}
    {p : WeightedTHCITPair n (partitionToComp mu).length} :
    p ∈ pairSetSymBig lam mu ↔
      (∀ i, 0 ≤ p.2.1.delta i) ∧ (decComp p.2.1.content).parts = lam.parts ∧
        p.2.2 ∈ itFinset p.1.1 (partitionToComp mu) := by
  classical simp [pairSetSymBig]

/-- The finite set $D_{\lambda,\mu} \subseteq E_{\lambda,\mu}$ of pairs `(T, S)` whose immaculate
tableau `S` has no bad cells (equivalently, `S` is a semistandard Young tableau of partition
shape). -/
noncomputable def pairSetSym {n : ℕ} (lam mu : n.Partition) :
    Finset (WeightedTHCITPair n (partitionToComp mu).length) := by
  classical
  exact (pairSetSymBig lam mu).filter fun p ↦ ∀ i j, ¬ IsBadCell p.2.2.1 i j

@[simp]
theorem mem_pairSetSym {n : ℕ} {lam mu : n.Partition}
    {p : WeightedTHCITPair n (partitionToComp mu).length} :
    p ∈ pairSetSym lam mu ↔
      p ∈ pairSetSymBig lam mu ∧ ∀ i j, ¬ IsBadCell p.2.2.1 i j := by
  classical simp [pairSetSym]

/-- $D_{\lambda,\mu}$ is a subset of $E_{\lambda,\mu}$. -/
theorem pairSetSym_subset_pairSetSymBig {n : ℕ} (lam mu : n.Partition) :
    pairSetSym lam mu ⊆ pairSetSymBig lam mu :=
  fun _ hp ↦ (mem_pairSetSym.mp hp).1

/-- Observation 1 (invariance): `psiPair` maps $E_{\lambda,\mu}$ into $E_{\lambda,\mu}$. -/
theorem psiPair_mem_pairSetSymBig {n : ℕ} {lam mu : n.Partition}
    {p : WeightedTHCITPair n (partitionToComp mu).length} (hp : p ∈ pairSetSymBig lam mu) :
    psiPair p ∈ pairSetSymBig lam mu := by
  rcases Nat.eq_zero_or_pos (tailSplitK p.2.1 p.2.2) with hk0 | hk
  · rwa [psiPair_of_tailSplitK_eq_zero hk0]
  · rcases mem_pairSetSymBig.mp hp with ⟨hδ, hdec, hS⟩
    have hSpos (c : Fin (partitionToComp mu).length) : 0 < p.2.2.1.content c :=
      (mem_itFinset.mp hS c) ▸ (partitionToComp mu)[c].pos
    rcases psiPair_of_pos hδ hSpos hk with ⟨_, hVc, _, hUc, hVδ, _⟩
    exact mem_pairSetSymBig.mpr
      ⟨hVδ, by rw [hVc]; exact hdec,
       mem_itFinset.mpr fun c ↦ by rw [hUc]; exact mem_itFinset.mp hS c⟩

/-- Observation 1 (sign reversal): when `lam ≠ mu`, `psiPair` reverses the sign on
$E_{\lambda,\mu}$. -/
theorem psiPair_sgn_of_mem_pairSetSymBig {n : ℕ} {lam mu : n.Partition} (hne : lam ≠ mu)
    {p : WeightedTHCITPair n (partitionToComp mu).length} (hp : p ∈ pairSetSymBig lam mu) :
    (psiPair p).2.1.sgn = -p.2.1.sgn := by
  rcases mem_pairSetSymBig.mp hp with ⟨hδ, hdec, hS⟩
  have hSpos (c : Fin (partitionToComp mu).length) : 0 < p.2.2.1.content c :=
    (mem_itFinset.mp hS c) ▸ (partitionToComp mu)[c].pos
  have hk : 0 < tailSplitK p.2.1 p.2.2 := by
    refine Nat.pos_of_ne_zero fun hk0 ↦ hne ?_
    have hTc := (tailSplitK_eq_zero_iff hδ hSpos).mp hk0
    have hμ : (List.ofFn fun c : Fin (partitionToComp mu).length ↦
        Nat.toPNat (p.2.2.1.content c) (hSpos c)) = partitionToComp mu :=
      List.ext_getElem (by simp) fun i hi _ ↦ PNat.eq (by
        rw [List.getElem_ofFn]; exact mem_itFinset.mp hS ⟨i, by simpa using hi⟩)
    rw [hμ] at hTc
    apply Nat.Partition.ext
    rw [← hdec, hTc, decComp_parts, map_val_partitionToComp,
      YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  exact (psiPair_of_pos hδ hSpos hk).2.2.1

private lemma pairwise_ge_of_no_badCell {γ : List ℕ+} {T : ImmaculateTableau γ}
    (h : ∀ i j, ¬ IsBadCell T i j) : (γ.map PNat.val).Pairwise (· ≥ ·) := by
  have hstep : ∀ k (hk : k + 1 < γ.length), (γ[k + 1]).val ≤ (γ[k]'(by omega)).val := fun k hk ↦ by
    by_contra hlt; push Not at hlt
    exact h (k + 1) (γ[k]'(by omega)).val ⟨mem_compDiagramList.mpr ⟨hk, hlt⟩, Nat.succ_pos k,
      Or.inl fun hmem ↦ lt_irrefl _ (mem_compDiagramList.mp hmem).2⟩
  have hadd : ∀ i d (hid : i + d < γ.length), (γ[i + d]'hid).val ≤ (γ[i]'(by omega)).val := by
    intro i d; induction d with
    | zero => intro _; exact le_rfl
    | succ d ih => intro hid; exact (hstep (i + d) hid).trans (ih (by omega))
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
  simp only [List.getElem_map]; exact hadd i d (by simpa using hj)

private lemma exists_partition_eq_of_pairwise_ge {n : ℕ} {γ : List ℕ+}
    (hγ : γ ∈ NSym.compsOfWeight n) (hp : (γ.map PNat.val).Pairwise (· ≥ ·)) :
    ∃ ν : n.Partition, γ = partitionToComp ν := by
  let ν : n.Partition :=
    { parts := ↑(γ.map PNat.val)
      parts_pos := fun hx ↦ by
        rcases List.mem_map.mp (Multiset.mem_coe.mp hx) with ⟨a, _, rfl⟩; exact a.pos
      parts_sum := by simpa [NSym.compWeight_def] using NSym.mem_compsOfWeight_iff.mp hγ }
  refine ⟨ν, List.map_injective_iff.mpr (fun _ _ h ↦ PNat.eq h) ?_⟩
  rw [map_val_partitionToComp, YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  have hperm : (ν.parts.sort (· ≥ ·)).Perm (γ.map PNat.val) :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq ν.parts (· ≥ ·))
  exact (hperm.eq_of_pairwise' (ν.parts.pairwise_sort (· ≥ ·)) hp).symm

/-- Observation 2: a pair in $E_{\lambda,\mu}$ lies in $D_{\lambda,\mu}$ iff its shape is a
partition $\nu \vdash n$ and its tableau is the embedding of a semistandard Young tableau of shape
$\nu$. -/
theorem mem_pairSetSym_iff_ssyt {n : ℕ} {lam mu : n.Partition}
    {p : WeightedTHCITPair n (partitionToComp mu).length} :
    p ∈ pairSetSym lam mu ↔
      p ∈ pairSetSymBig lam mu ∧
        ∃ ν : n.Partition, ∃ hγ : p.1.1 = partitionToComp ν,
          ∃ S' : SemistandardYoungTableau (YoungDiagram.ofPartition ν),
            hγ ▸ p.2.2.1 = toImmaculateTableau S' := by
  constructor
  · intro hp; rcases mem_pairSetSym.mp hp with ⟨hpE, hnobad⟩; refine ⟨hpE, ?_⟩
    obtain ⟨ν, hγ⟩ := exists_partition_eq_of_pairwise_ge p.1.2 (pairwise_ge_of_no_badCell hnobad)
    rcases p with ⟨⟨γ, hγw⟩, T, S⟩; dsimp only at hγ hnobad ⊢; subst hγ
    obtain ⟨S', hS'⟩ := (no_badCell_iff S.1).mp hnobad; exact ⟨ν, rfl, S', hS'.symm⟩
  · rintro ⟨hpE, ν, hγ, S', hS'⟩; refine mem_pairSetSym.mpr ⟨hpE, ?_⟩
    rcases p with ⟨⟨γ, hγw⟩, T, S⟩; dsimp only at hγ hS' ⊢; subst hγ
    exact (no_badCell_iff S.1).mpr ⟨S', hS'.symm⟩

private noncomputable def ssytContentEquivNoBadIT {n : ℕ} (ν mu : n.Partition) :
    {S : SemistandardYoungTableau (YoungDiagram.ofPartition ν) //
      ⇑S.content = (YoungDiagram.ofPartition mu).rowLen} ≃
    {S : BoundedIT (partitionToComp mu).length (partitionToComp ν) //
      S ∈ itFinset (partitionToComp ν) (partitionToComp mu) ∧ ∀ i j, ¬ IsBadCell S.1 i j} where
  toFun S :=
    ⟨⟨toImmaculateTableau S.1, fun i j hij ↦ by
        have hmem : (i, j) ∈ YoungDiagram.ofPartition ν := by simpa using hij
        have hpos : 0 < S.1.content (S.1 i j) := by
          rw [SemistandardYoungTableau.content_apply, Finset.card_pos]
          exact ⟨(i, j), mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hmem, rfl⟩⟩
        rw [S.2] at hpos; by_contra hge
        have h0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (μ := YoungDiagram.ofPartition mu)
          (by simpa [YoungDiagram.colLen_zero_ofPartition, length_partitionToComp] using
            Nat.le_of_not_lt hge)
        omega⟩,
      ⟨mem_itFinset.mpr fun c ↦ by
        change (toImmaculateTableau S.1).content c.1 = (partitionToComp mu)[c].val
        rw [content_toImmaculateTableau, S.2, Fin.getElem_fin,
          partitionToComp_getElem_eq_rowLen mu c.1 c.2],
       (no_badCell_iff _).mpr ⟨S.1, rfl⟩⟩⟩
  invFun S :=
    ⟨(ssytEquivNoBadCellIT ν).symm ⟨S.1.1, S.2.2⟩, funext fun r ↦ by
      have hto : toImmaculateTableau ((ssytEquivNoBadCellIT ν).symm ⟨S.1.1, S.2.2⟩) = S.1.1 :=
        congrArg Subtype.val ((ssytEquivNoBadCellIT ν).apply_symm_apply ⟨S.1.1, S.2.2⟩)
      rw [← content_toImmaculateTableau, hto]
      by_cases hr : r < (partitionToComp mu).length
      · rw [mem_itFinset.mp S.2.1 ⟨r, hr⟩, Fin.getElem_fin,
          partitionToComp_getElem_eq_rowLen mu r hr]
      · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (μ := YoungDiagram.ofPartition mu)
          (by simpa [YoungDiagram.colLen_zero_ofPartition, length_partitionToComp] using
            Nat.le_of_not_lt hr),
          ImmaculateTableau.content_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc hcr; have hlt := S.1.2 c.1 c.2 hc; omega⟩
  left_inv S := by
    have h := (ssytEquivNoBadCellIT ν).apply_symm_apply
      ⟨toImmaculateTableau S.1, (no_badCell_iff _).mpr ⟨S.1, rfl⟩⟩
    exact Subtype.ext (toImmaculateTableau_injective (congrArg Subtype.val h))
  right_inv S := by
    have h : toImmaculateTableau ((ssytEquivNoBadCellIT ν).symm ⟨S.1.1, S.2.2⟩) = S.1.1 :=
      congrArg Subtype.val ((ssytEquivNoBadCellIT ν).apply_symm_apply ⟨S.1.1, S.2.2⟩)
    exact Subtype.ext (Subtype.ext h)

private lemma card_noBadIT_eq_kostkaNumber {n : ℕ} (ν mu : n.Partition) :
    ((itFinset (partitionToComp ν) (partitionToComp mu)).filter
      fun S : BoundedIT (partitionToComp mu).length (partitionToComp ν) ↦
        @decide (∀ i j, ¬ IsBadCell S.1 i j) (Classical.propDecidable _)).card =
      TauCeti.kostkaNumber ν mu := by
  rw [TauCeti.kostkaNumber_def, TauCeti.diagramKostkaNumber_def,
    ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  have heq : {S : BoundedIT (partitionToComp mu).length (partitionToComp ν) //
      S ∈ (itFinset (partitionToComp ν) (partitionToComp mu)).filter
        fun S ↦ @decide (∀ i j, ¬ IsBadCell S.1 i j) (Classical.propDecidable _)} ≃
      {S : BoundedIT (partitionToComp mu).length (partitionToComp ν) //
        S ∈ itFinset (partitionToComp ν) (partitionToComp mu) ∧ ∀ i j, ¬ IsBadCell S.1 i j} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp [mem_filter]
  exact Nat.card_congr (heq.trans (ssytContentEquivNoBadIT ν mu).symm)

private lemma inv_kostkaMatrix_eq_sum_thc {n : ℕ} (lam ν : n.Partition) :
    (kostkaMatrix n)⁻¹ lam ν =
      ∑ T ∈ Finset.univ.filter (fun T : THC (partitionToComp ν) ↦
        (∀ i, 0 ≤ T.delta i) ∧ (decComp T.content).parts = lam.parts), (T.sgn : ℤ) := by
  classical
  rw [eq_kostka_inv_in_terms_thc]
  let thcL := Finset.univ.filter fun T : THC (partitionToComp ν) ↦
    (∀ i, 0 ≤ T.delta i) ∧ (decComp T.content).parts = lam.parts
  have hmaps : ∀ T ∈ thcL,
      T.content ∈ (NSym.compsOfWeight n).filter fun α ↦ (decComp α).parts = lam.parts := by
    intro T hT; rcases (mem_filter.mp hT).2 with ⟨hδ, hdec⟩
    exact mem_filter.mpr ⟨NSym.mem_compsOfWeight_iff.mpr ((compWeight_eq_of_mem_thcSet
      ((mem_thcSet_iff _ _ T).mpr ⟨hδ, rfl⟩)).trans (compWeight_partitionToComp ν)), hdec⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [thcSignedCard_def]; congr 1; ext T
  simp only [thcL, mem_filter, mem_univ, true_and, mem_thcSet_iff]
  exact ⟨fun ⟨hδ, hTc⟩ ↦ ⟨⟨hδ, hTc ▸ (mem_filter.mp hα).2⟩, hTc⟩, fun ⟨⟨hδ, _⟩, hTc⟩ ↦ ⟨hδ, hTc⟩⟩

/-- **Signed pair-set setup for $(K^{-1}K)_{\lambda,\mu}$** (`eq: KinvK-sym-setup`):
$(K^{-1}K)_{\lambda,\mu} = \sum_{(T,S) \in D_{\lambda,\mu}} \mathrm{sgn}(T)$. -/
theorem eq_KinvK_sym_setup {n : ℕ} (lam mu : n.Partition) :
    ((kostkaMatrix n)⁻¹ * kostkaMatrix n) lam mu =
      ∑ p ∈ pairSetSym lam mu, (p.2.1.sgn : ℤ) := by
  classical
  have hmaps : ∀ p ∈ pairSetSym lam mu,
      p.1.1 ∈ Finset.univ.image (partitionToComp (n := n)) := fun p hp ↦ by
    obtain ⟨_, ν, hγ, _, _⟩ := mem_pairSetSym_iff_ssyt.mp hp
    exact mem_image.mpr ⟨ν, mem_univ ν, hγ.symm⟩
  symm
  rw [← Finset.sum_fiberwise_of_maps_to hmaps,
    Finset.sum_image fun _ _ _ _ h ↦ partitionToComp_injective h, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  let thcL := Finset.univ.filter fun T : THC (partitionToComp ν) ↦
    (∀ i, 0 ≤ T.delta i) ∧ (decComp T.content).parts = lam.parts
  let itGood := (itFinset (partitionToComp ν) (partitionToComp mu)).filter
    fun S : BoundedIT (partitionToComp mu).length (partitionToComp ν) ↦
      @decide (∀ i j, ¬ IsBadCell S.1 i j) (Classical.propDecidable _)
  have hfib : ∑ p ∈ (pairSetSym lam mu).filter (fun p ↦ p.1.1 = partitionToComp ν),
        (p.2.1.sgn : ℤ) = ∑ x ∈ thcL ×ˢ itGood, (x.1.sgn : ℤ) := by
    refine Finset.sum_bij'
      (fun p hp ↦ (cast (congrArg THC (mem_filter.mp hp).2) p.2.1,
        cast (congrArg (BoundedIT (partitionToComp mu).length) (mem_filter.mp hp).2) p.2.2))
      (fun x _ ↦ ⟨⟨partitionToComp ν,
        NSym.mem_compsOfWeight_iff.mpr (compWeight_partitionToComp ν)⟩, x.1, x.2⟩)
      ?_ ?_ ?_ (fun _ _ ↦ rfl) ?_
    · rintro ⟨⟨γ, _⟩, T, S⟩ hp
      rcases mem_filter.mp hp with ⟨hpD, hpg⟩; dsimp only at hpg; subst hpg
      rcases mem_pairSetSym.mp hpD with ⟨hpE, hnobad⟩
      rcases mem_pairSetSymBig.mp hpE with ⟨hδ, hdec, hS⟩
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hδ, hdec⟩,
        mem_filter.mpr ⟨hS, by simpa using hnobad⟩⟩
    · intro x hx
      rcases mem_product.mp hx with ⟨hT, hS⟩
      rcases (mem_filter.mp hT).2 with ⟨hδ, hdec⟩
      rcases mem_filter.mp hS with ⟨hSit, hnobad⟩
      exact mem_filter.mpr ⟨mem_pairSetSym.mpr
        ⟨mem_pairSetSymBig.mpr ⟨hδ, hdec, hSit⟩, by simpa using hnobad⟩, rfl⟩
    · rintro ⟨⟨γ, _⟩, T, S⟩ hp; have hpg : γ = partitionToComp ν := (mem_filter.mp hp).2
      subst hpg; rfl
    · rintro ⟨⟨γ, _⟩, T, S⟩ hp; have hpg : γ = partitionToComp ν := (mem_filter.mp hp).2
      subst hpg; rfl
  rw [hfib, Finset.sum_product, inv_kostkaMatrix_eq_sum_thc lam ν, kostkaMatrix_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, card_noBadIT_eq_kostkaNumber ν mu]

private lemma list_take_perm_le (l₁ l₂ : List ℕ) (hp : l₁.Perm l₂)
    (hs : l₂.Pairwise (· ≥ ·)) (k : ℕ) : (l₁.take k).sum ≤ (l₂.take k).sum := by
  have hmono : ∀ (a : ℕ) (l : List ℕ) (m : ℕ), l.Pairwise (· ≥ ·) → (∀ x ∈ l, x ≤ a) →
      (l.take m).sum ≤ ((a :: l).take m).sum := by
    intro a l m hl ha; induction m generalizing a l with
    | zero => simp
    | succ m ih =>
      cases l with
      | nil => simp
      | cons b ls =>
        rcases List.pairwise_cons.mp hl with ⟨hb, hls⟩
        simpa [List.take_succ_cons, List.sum_cons] using add_le_add
          (ha b List.mem_cons_self) (ih b ls hls hb)
  have hsub : ∀ {s t : List ℕ}, s.Sublist t → t.Pairwise (· ≥ ·) →
      s.sum ≤ (t.take s.length).sum := by
    intro s t hst; induction hst with
    | slnil => intro _; simp
    | cons a _ ih => intro ht; rcases List.pairwise_cons.mp ht with ⟨ha, ht'⟩
                     exact (ih ht').trans (hmono a _ _ ht' ha)
    | cons_cons a _ ih => intro ht; rcases List.pairwise_cons.mp ht with ⟨_, ht'⟩
                          simpa [List.take_succ_cons, List.sum_cons] using ih ht'
  obtain ⟨s, hsp, hs_sub⟩ := (List.take_sublist k l₁).subperm.trans hp.subperm
  rw [← hsp.sum_eq]; refine (hsub hs_sub hs).trans ?_
  have hslen : s.length ≤ k := hsp.length_eq.le.trans (List.length_take_le k l₁)
  rw [← min_eq_left hslen, ← List.take_take]
  exact (List.take_sublist s.length _).sum_le_sum fun _ _ ↦ Nat.zero_le _

/-- **Diagonal uniqueness on $D_{\lambda,\lambda}$**: `pairSetSym lam lam` consists of the unique
highest-weight identity pair of shape `partitionToComp lam`. -/
theorem pairSetSym_self_eq_singleton {n : ℕ} (lam : n.Partition) :
    pairSetSym lam lam =
      {⟨⟨partitionToComp lam, NSym.mem_compsOfWeight_iff.mpr (compWeight_partitionToComp lam)⟩,
        (permToTHC _ 1 : THC (partitionToComp lam)),
        highestWeightBoundedIT (partitionToComp lam)⟩} := by
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨?_, fun p hp ↦ ?_⟩
  · refine mem_pairSetSym_iff_ssyt.mpr ⟨mem_pairSetSymBig.mpr ⟨?_, ?_, ?_⟩, lam, rfl,
        SemistandardYoungTableau.highestWeight (YoungDiagram.ofPartition lam), ?_⟩
    · intro i; rw [(permToTHC _ 1 : THC (partitionToComp lam)).delta_eq, perm_permToTHC]; simp
    · rw [(content_eq_shape_iff_perm_eq_one _).mpr (perm_permToTHC _ 1), decComp_parts,
        map_val_partitionToComp, YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
    · rw [itFinset_self_eq_singleton, mem_singleton]
    · exact ImmaculateTableau.ext_apply fun i j ↦ by
        change ImmaculateTableau.highestWeightIT (partitionToComp lam) i j = _
        simp [ImmaculateTableau.highestWeightIT_apply, toImmaculateTableau_apply,
          SemistandardYoungTableau.highestWeight_apply]
  · obtain ⟨hpE, ν, hγ, S', hS'⟩ := mem_pairSetSym_iff_ssyt.mp hp
    rcases p with ⟨⟨γ, hγw⟩, T, S⟩; dsimp only at hpE hγ hS'; subst hγ
    rcases mem_pairSetSymBig.mp hpE with ⟨hδ, hdec, hSit⟩
    have hkn : TauCeti.kostkaNumber ν lam ≠ 0 := by
      rw [← card_noBadIT_eq_kostkaNumber ν lam]
      exact (Finset.card_pos.mpr ⟨S, mem_filter.mpr ⟨hSit, by
        simpa using (no_badCell_iff S.1).mpr ⟨S', hS'.symm⟩⟩⟩).ne'
    have hdom_ν : CompDominates (partitionToComp ν) (partitionToComp lam) :=
      compDominates_partitionToComp_iff.mpr (TauCeti.dominates_of_kostkaNumber_ne_zero hkn)
    have hdom_T : CompDominates T.content (partitionToComp ν) :=
      (compDominates_iff _ _).mpr (sum_take_le_of_thc ((mem_thcSet_iff _ _ T).mpr ⟨hδ, rfl⟩))
    have hperm : (T.content.map PNat.val).Perm (lam.parts.sort (· ≥ ·)) := by
      rw [← Multiset.coe_eq_coe, ← decComp_parts, hdec, Multiset.sort_eq]
    have hdom_lam : CompDominates (partitionToComp lam) T.content :=
      (compDominates_iff _ _).mpr fun k ↦ by
        rw [map_val_partitionToComp, YoungDiagram.rowLens_ofPartition_eq_sort_parts]
        exact list_take_perm_le _ _ hperm (lam.parts.pairwise_sort (· ≥ ·)) k
    have hν_eq : ν = lam := partitionToComp_injective
      (compLexGe_antisymm hdom_ν.compLexGe (hdom_lam.trans hdom_T).compLexGe)
    subst hν_eq
    have hTc : T.content = partitionToComp ν :=
      compLexGe_antisymm hdom_T.compLexGe hdom_lam.compLexGe
    have hT_eq : T = (permToTHC _ 1 : THC (partitionToComp ν)) :=
      (thc_self_unique (partitionToComp ν) ▸ mem_singleton).mp
        ((mem_thcSet_iff _ _ T).mpr ⟨hδ, hTc⟩)
    have hS_eq : S = highestWeightBoundedIT (partitionToComp ν) :=
      (itFinset_self_eq_singleton (partitionToComp ν) ▸ mem_singleton).mp hSit
    subst hT_eq; subst hS_eq; rfl

/-- The diagonal signed sum over $D_{\lambda,\lambda}$ equals `1`. -/
@[simp]
theorem sum_sgn_pairSetSym_self {n : ℕ} (lam : n.Partition) :
    ∑ p ∈ pairSetSym lam lam, (p.2.1.sgn : ℤ) = 1 := by
  rw [pairSetSym_self_eq_singleton, Finset.sum_singleton, sgn_permToTHC_one]; rfl

end PairSetsSym

/-! ### Bad-Cell Involution $\theta_{\lambda,\mu}$ (`alg:Bad-Involution`) -/

section ThetaInvolution

/-- The finite set of all bad cells of `T : ImmaculateTableau γ`. -/
def badCells {γ : List ℕ+} (T : ImmaculateTableau γ) : Finset (ℕ × ℕ) :=
  (compDiagramList γ).filter fun c ↦ IsBadCell T c.1 c.2

@[simp]
theorem mem_badCells {γ : List ℕ+} {T : ImmaculateTableau γ} {c : ℕ × ℕ} :
    c ∈ badCells T ↔ IsBadCell T c.1 c.2 := by
  simp only [badCells, mem_filter, and_iff_right_iff_imp]; exact fun h ↦ h.1

theorem badCells_nonempty_iff {γ : List ℕ+} {T : ImmaculateTableau γ} :
    (badCells T).Nonempty ↔ ∃ i j, IsBadCell T i j :=
  ⟨fun ⟨⟨i, j⟩, h⟩ ↦ ⟨i, j, mem_badCells.mp h⟩, fun ⟨i, j, h⟩ ↦ ⟨(i, j), mem_badCells.mpr h⟩⟩

/-- The leftmost column index `j₀` containing a bad cell of `T`. -/
def minBadCol {γ : List ℕ+} (T : ImmaculateTableau γ) (hbad : ∃ i j, IsBadCell T i j) : ℕ :=
  ((badCells T).image Prod.snd).min' ((badCells_nonempty_iff.mpr hbad).image Prod.snd)

private def badRowsInMinCol {γ : List ℕ+} (T : ImmaculateTableau γ)
    (hbad : ∃ i j, IsBadCell T i j) : Finset ℕ :=
  ((badCells T).filter fun c ↦ c.2 = minBadCol T hbad).image Prod.fst

private lemma badRowsInMinCol_nonempty {γ : List ℕ+} (T : ImmaculateTableau γ)
    (hbad : ∃ i j, IsBadCell T i j) : (badRowsInMinCol T hbad).Nonempty := by
  rcases mem_image.mp (Finset.min'_mem ((badCells T).image Prod.snd)
    ((badCells_nonempty_iff.mpr hbad).image Prod.snd)) with ⟨c, hc, hcs⟩
  exact ⟨c.1, mem_image.mpr ⟨c, mem_filter.mpr ⟨hc, hcs⟩, rfl⟩⟩

/-- The largest row index `t` such that `(t, minBadCol T hbad)` is a bad cell of `T`. -/
def maxBadRow {γ : List ℕ+} (T : ImmaculateTableau γ) (hbad : ∃ i j, IsBadCell T i j) : ℕ :=
  (badRowsInMinCol T hbad).max' (badRowsInMinCol_nonempty T hbad)

theorem isBadCell_maxBadRow_minBadCol {γ : List ℕ+} (T : ImmaculateTableau γ)
    (hbad : ∃ i j, IsBadCell T i j) :
    IsBadCell T (maxBadRow T hbad) (minBadCol T hbad) := by
  have hmem : maxBadRow T hbad ∈ badRowsInMinCol T hbad :=
    Finset.max'_mem (badRowsInMinCol T hbad) (badRowsInMinCol_nonempty T hbad)
  rcases mem_image.mp hmem with ⟨⟨i, j⟩, hij, hi⟩
  rcases mem_filter.mp hij with ⟨hbc, hjeq⟩
  dsimp only at hi hjeq; rw [← hi, ← hjeq]; exact mem_badCells.mp hbc

theorem one_le_maxBadRow {γ : List ℕ+} {T : ImmaculateTableau γ} (hbad : ∃ i j, IsBadCell T i j) :
    1 ≤ maxBadRow T hbad := (isBadCell_maxBadRow_minBadCol T hbad).2.1

theorem maxBadRow_lt {γ : List ℕ+} {T : ImmaculateTableau γ} (hbad : ∃ i j, IsBadCell T i j) :
    maxBadRow T hbad < γ.length :=
  (mem_compDiagramList.mp (isBadCell_maxBadRow_minBadCol T hbad).1).1

theorem minBadCol_lt_row {γ : List ℕ+} {T : ImmaculateTableau γ} (hbad : ∃ i j, IsBadCell T i j) :
    minBadCol T hbad < (γ[maxBadRow T hbad]'(maxBadRow_lt hbad)).val :=
  (mem_compDiagramList.mp (isBadCell_maxBadRow_minBadCol T hbad).1).2

theorem not_isBadCell_of_lt_minBadCol {γ : List ℕ+} {T : ImmaculateTableau γ}
    (hbad : ∃ i j, IsBadCell T i j) {i j : ℕ} (hj : j < minBadCol T hbad) :
    ¬ IsBadCell T i j := fun h ↦
  not_le_of_gt hj (Finset.min'_le ((badCells T).image Prod.snd) j
    (mem_image.mpr ⟨(i, j), mem_badCells.mpr h, rfl⟩))

theorem not_isBadCell_of_gt_maxBadRow {γ : List ℕ+} {T : ImmaculateTableau γ}
    (hbad : ∃ i j, IsBadCell T i j) {i : ℕ} (hi : maxBadRow T hbad < i) :
    ¬ IsBadCell T i (minBadCol T hbad) := fun h ↦
  not_le_of_gt hi (Finset.le_max' (badRowsInMinCol T hbad) i
    (mem_image.mpr ⟨(i, minBadCol T hbad), mem_filter.mpr ⟨mem_badCells.mpr h, rfl⟩, rfl⟩))

theorem one_le_minBadCol {γ : List ℕ+} (T : ImmaculateTableau γ)
    (hbad : ∃ i j, IsBadCell T i j) : 1 ≤ minBadCol T hbad := by
  by_contra hlt; have hj0 : minBadCol T hbad = 0 := by omega
  have hbc := isBadCell_maxBadRow_minBadCol T hbad; rw [hj0] at hbc
  rcases hbc with ⟨hcell, ht1, hnot | hle⟩
  · exact hnot (firstCol_mem_compDiagramList (by have := (mem_compDiagramList.mp hcell).1; omega))
  · exact not_lt_of_ge hle (T.firstCol_strict (by omega) hcell)

theorem two_le_row_maxBadRow {γ : List ℕ+} {T : ImmaculateTableau γ}
    (hbad : ∃ i j, IsBadCell T i j) :
    2 ≤ (γ[maxBadRow T hbad]'(maxBadRow_lt hbad)).val := by
  have := one_le_minBadCol T hbad; have := minBadCol_lt_row hbad; omega

theorem minBadCol_le_prev_row {γ : List ℕ+} (T : ImmaculateTableau γ)
    (hbad : ∃ i j, IsBadCell T i j) :
    minBadCol T hbad ≤ (γ[maxBadRow T hbad - 1]'(by have := maxBadRow_lt hbad; omega)).val := by
  have hj1 := one_le_minBadCol T hbad; have ht1 := one_le_maxBadRow hbad
  have ht := maxBadRow_lt hbad; have hjlt := minBadCol_lt_row hbad
  have hnot := not_isBadCell_of_lt_minBadCol hbad (i := maxBadRow T hbad)
    (j := minBadCol T hbad - 1) (by omega)
  have hmem : (maxBadRow T hbad, minBadCol T hbad - 1) ∈ compDiagramList γ :=
    mem_compDiagramList.mpr ⟨ht, by dsimp; omega⟩
  have hprev : (maxBadRow T hbad - 1, minBadCol T hbad - 1) ∈ compDiagramList γ := by
    by_contra hno; exact hnot ⟨hmem, ht1, Or.inl hno⟩
  have h2 := (mem_compDiagramList.mp hprev).2; dsimp at h2; omega

theorem prev_entry_lt_of_minBadCol {γ : List ℕ+} (T : ImmaculateTableau γ)
    (hbad : ∃ i j, IsBadCell T i j) :
    T (maxBadRow T hbad - 1) (minBadCol T hbad - 1) <
      T (maxBadRow T hbad) (minBadCol T hbad - 1) := by
  have hj1 := one_le_minBadCol T hbad; have ht1 := one_le_maxBadRow hbad
  have ht := maxBadRow_lt hbad; have hjlt := minBadCol_lt_row hbad
  have hnot := not_isBadCell_of_lt_minBadCol hbad (i := maxBadRow T hbad)
    (j := minBadCol T hbad - 1) (by omega)
  by_contra hge
  exact hnot ⟨mem_compDiagramList.mpr ⟨ht, by dsimp; omega⟩, ht1, Or.inr (Nat.le_of_not_lt hge)⟩

theorem minBadCol_eq_of_spec {γ : List ℕ+} {T : ImmaculateTableau γ}
    (hbad : ∃ i j, IsBadCell T i j) {j₀ : ℕ} (hex : ∃ i, IsBadCell T i j₀)
    (hmin : ∀ i j, j < j₀ → ¬ IsBadCell T i j) : minBadCol T hbad = j₀ :=
  le_antisymm
    (let ⟨i, hi⟩ := hex
     Finset.min'_le ((badCells T).image Prod.snd) j₀
       (mem_image.mpr ⟨(i, j₀), mem_badCells.mpr hi, rfl⟩))
    (by_contra fun hlt ↦ hmin _ _ (Nat.lt_of_not_ge hlt) (isBadCell_maxBadRow_minBadCol T hbad))

theorem maxBadRow_eq_of_spec {γ : List ℕ+} {T : ImmaculateTableau γ}
    (hbad : ∃ i j, IsBadCell T i j) {t₀ : ℕ} (ht : IsBadCell T t₀ (minBadCol T hbad))
    (hmax : ∀ i, t₀ < i → ¬ IsBadCell T i (minBadCol T hbad)) : maxBadRow T hbad = t₀ :=
  le_antisymm
    (by_contra fun hgt ↦ hmax _ (Nat.lt_of_not_ge hgt) (isBadCell_maxBadRow_minBadCol T hbad))
    (Finset.le_max' (badRowsInMinCol T hbad) t₀
      (mem_image.mpr ⟨(t₀, minBadCol T hbad), mem_filter.mpr ⟨mem_badCells.mpr ht, rfl⟩, rfl⟩))

/-- Shape transformation of `alg:Bad-Involution`: replaces rows `t - 1` and `t` with lengths
`γ[t] - 1` and `γ[t - 1] + 1`. -/
def thetaShape (γ : List ℕ+) (t : ℕ) (ht1 : 1 ≤ t) (ht : t < γ.length)
    (ht2 : 2 ≤ (γ[t]'ht).val) : List ℕ+ :=
  List.ofFn fun i : Fin γ.length ↦
    if i.1 = t - 1 then ⟨(γ[t]'ht).val - 1, Nat.sub_pos_of_lt ht2⟩
    else if i.1 = t then ⟨(γ[t - 1]'(by omega)).val + 1, Nat.succ_pos _⟩
    else γ[i]

@[simp]
theorem length_thetaShape (γ : List ℕ+) (t : ℕ) (ht1 : 1 ≤ t) (ht : t < γ.length)
    (ht2 : 2 ≤ (γ[t]'ht).val) : (thetaShape γ t ht1 ht ht2).length = γ.length := by
  simp [thetaShape]

@[simp]
theorem val_getElem_thetaShape (γ : List ℕ+) (t : ℕ) (ht1 : 1 ≤ t) (ht : t < γ.length)
    (ht2 : 2 ≤ (γ[t]'ht).val) (i : ℕ) (hi : i < (thetaShape γ t ht1 ht ht2).length) :
    ((thetaShape γ t ht1 ht ht2)[i]'hi).val =
      if i = t - 1 then (γ[t]'ht).val - 1
      else if i = t then (γ[t - 1]'(by omega)).val + 1
      else (γ[i]'(Nat.lt_of_lt_of_eq hi (length_thetaShape ..))).val := by
  simp only [thetaShape, List.getElem_ofFn]; by_cases h1 : i = t - 1
  · simp [h1]
  · by_cases h2 : i = t <;> simp [h1, h2, show t ≠ t - 1 by omega]

theorem compWeight_thetaShape (γ : List ℕ+) (t : ℕ) (ht1 : 1 ≤ t) (ht : t < γ.length)
    (ht2 : 2 ≤ (γ[t]'ht).val) :
    NSym.compWeight (thetaShape γ t ht1 ht ht2) = NSym.compWeight γ := by
  have hsum (α : List ℕ+) : NSym.compWeight α = ∑ i : Fin α.length, α[i].val := by
    rw [NSym.compWeight_def, show α.map PNat.val = List.ofFn fun i : Fin α.length ↦ α[i].val from
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.sum_ofFn]
  rw [hsum, hsum, Fintype.sum_equiv (finCongr (length_thetaShape γ t ht1 ht ht2))
    (fun i ↦ (thetaShape γ t ht1 ht ht2)[i].val)
    (fun i : Fin γ.length ↦ ((thetaShape γ t ht1 ht ht2)[i.1]'(by simp)).val) (fun _ ↦ rfl)]
  let r₁ : Fin γ.length := ⟨t - 1, by omega⟩
  let r₂ : Fin γ.length := ⟨t, ht⟩
  have hne : r₂ ≠ r₁ := Fin.ne_of_val_ne (by dsimp [r₁, r₂]; omega)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₂⟩),
    ← Finset.add_sum_erase Finset.univ (fun i : Fin γ.length ↦ γ[i].val) (Finset.mem_univ r₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₂⟩)]
  have hrest :
      ∑ i ∈ (Finset.univ.erase r₁).erase r₂, ((thetaShape γ t ht1 ht ht2)[i.1]'(by simp)).val =
        ∑ i ∈ (Finset.univ.erase r₁).erase r₂, γ[i].val :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi2 : i.1 ≠ t := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
      have hi1 : i.1 ≠ t - 1 :=
        Fin.val_ne_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))
      rw [val_getElem_thetaShape, ite_eq_right hi1, ite_eq_right hi2]; rfl
  rw [hrest, val_getElem_thetaShape, val_getElem_thetaShape]
  simp only [r₁, r₂, ↓reduceIte, ite_eq_right (show t ≠ t - 1 by omega), Fin.getElem_fin]
  omega

/-- Shorthand for the shape produced by `alg:Bad-Involution` on `T`. -/
abbrev thetaShapeOf {γ : List ℕ+} (T : ImmaculateTableau γ) (hbad : ∃ i j, IsBadCell T i j) :
    List ℕ+ :=
  thetaShape γ (maxBadRow T hbad) (one_le_maxBadRow hbad) (maxBadRow_lt hbad)
    (two_le_row_maxBadRow hbad)

private lemma sortedLE_take_list {l : List ℕ} (h : l.SortedLE) (k : ℕ) : (l.take k).SortedLE :=
  List.sortedLE_iff_pairwise.mpr (h.pairwise.sublist (List.take_sublist k l))

private lemma sortedLE_drop_list {l : List ℕ} (h : l.SortedLE) (k : ℕ) : (l.drop k).SortedLE :=
  List.sortedLE_iff_pairwise.mpr (h.pairwise.sublist (List.drop_sublist k l))

private lemma sortedLE_append_list {l₁ l₂ : List ℕ} (h₁ : l₁.SortedLE) (h₂ : l₂.SortedLE)
    (hc : ∀ x ∈ l₁, ∀ y ∈ l₂, x ≤ y) : (l₁ ++ l₂).SortedLE :=
  List.sortedLE_iff_pairwise.mpr (List.pairwise_append.mpr ⟨h₁.pairwise, h₂.pairwise, hc⟩)

private lemma mem_tabRowList_lt' {γ : List ℕ+} {m : ℕ} (S : BoundedIT m γ) (i : Fin γ.length)
    {x : ℕ} (hx : x ∈ tabRowList S.1 i) : x < m := by
  rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
  exact S.2 i.1 j.1 (mem_compDiagramList.mpr ⟨i.2, j.2⟩)

/-- Tableau transition $U \mapsto U'$ of `alg:Bad-Involution` swapping `P = {(t, j) | j > j₀}`
and `Q = {(t - 1, j) | j ≥ j₀}`. -/
def thetaTab {γ : List ℕ+} {m : ℕ} (U : BoundedIT m γ) (hbad : ∃ i j, IsBadCell U.1 i j) :
    BoundedIT m (thetaShapeOf U.1 hbad) :=
  let j₀ := minBadCol U.1 hbad
  let t := maxBadRow U.1 hbad
  have hbc : IsBadCell U.1 t j₀ := isBadCell_maxBadRow_minBadCol U.1 hbad
  have ht1 : 1 ≤ t := one_le_maxBadRow hbad
  have ht : t < γ.length := maxBadRow_lt hbad
  have hj1 : 1 ≤ j₀ := one_le_minBadCol U.1 hbad
  have hj_lt : j₀ < (γ[t]'ht).val := minBadCol_lt_row hbad
  have ht2 : 2 ≤ (γ[t]'ht).val := two_le_row_maxBadRow hbad
  have hj_prev : j₀ ≤ (γ[t - 1]'(by omega)).val := minBadCol_le_prev_row U.1 hbad
  let γ' := thetaShapeOf U.1 hbad
  have hlenγ : γ'.length = γ.length := length_thetaShape ..
  let rows : Fin γ'.length → List ℕ := fun i ↦
    if i.1 = t - 1 then
      (tabRowList U.1 ⟨t - 1, by omega⟩).take j₀ ++ (tabRowList U.1 ⟨t, ht⟩).drop (j₀ + 1)
    else if i.1 = t then
      (tabRowList U.1 ⟨t, ht⟩).take (j₀ + 1) ++ (tabRowList U.1 ⟨t - 1, by omega⟩).drop j₀
    else tabRowList U.1 ⟨i.1, hlenγ ▸ i.2⟩
  have hlen (i : Fin γ'.length) : (rows i).length = γ'[i].val := by
    dsimp only [rows, γ', thetaShapeOf]; rw [Fin.getElem_fin, val_getElem_thetaShape]
    change List.length (if i.1 = t - 1 then _ else if i.1 = t then _ else _) =
      if i.1 = t - 1 then (γ[t]'ht).val - 1 else if i.1 = t then (γ[t - 1]'(by omega)).val + 1
      else (γ[i.1]'(hlenγ ▸ i.2)).val
    split_ifs <;> simp only [List.length_append, List.length_take, List.length_drop,
      length_tabRowList, Fin.getElem_fin]
    · rw [Nat.min_eq_left hj_prev]; omega
    · rw [Nat.min_eq_left (by omega : j₀ + 1 ≤ (γ[t]'ht).val)]; omega
  mkBoundedITFromRows m γ' rows hlen
    (fun i ↦ by
      dsimp only [rows]; split_ifs with h1 h2
      · refine sortedLE_append_list (sortedLE_take_list (sortedLE_tabRowList _ _) _)
          (sortedLE_drop_list (sortedLE_tabRowList _ _) _) fun x hx y hy ↦ ?_
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hy
        rw [List.length_take, length_tabRowList, Fin.getElem_fin, Nat.min_eq_left hj_prev] at ha
        rw [List.length_drop, length_tabRowList, Fin.getElem_fin] at hb; dsimp only at hb
        rw [List.getElem_take, getElem_tabRowList, List.getElem_drop, getElem_tabRowList]
        have hstep1 : U.1 (t - 1) a ≤ U.1 (t - 1) (j₀ - 1) :=
          U.1.row_weak_of_le (by omega) (mem_compDiagramList.mpr ⟨by omega, by dsimp; omega⟩)
        have hstep2 : U.1 (t - 1) (j₀ - 1) < U.1 t (j₀ - 1) := prev_entry_lt_of_minBadCol U.1 hbad
        have hstep3 : U.1 t (j₀ - 1) ≤ U.1 t (j₀ + 1 + b) :=
          U.1.row_weak_of_le (by omega) (mem_compDiagramList.mpr ⟨ht, by dsimp; omega⟩)
        exact hstep1.trans (hstep2.le.trans hstep3)
      · refine sortedLE_append_list (sortedLE_take_list (sortedLE_tabRowList _ _) _)
          (sortedLE_drop_list (sortedLE_tabRowList _ _) _) fun x hx y hy ↦ ?_
        obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hy
        rw [List.length_take, length_tabRowList, Fin.getElem_fin,
          Nat.min_eq_left (by omega : j₀ + 1 ≤ (γ[t]'ht).val)] at ha
        rw [List.length_drop, length_tabRowList, Fin.getElem_fin] at hb; dsimp only at hb
        rw [List.getElem_take, getElem_tabRowList, List.getElem_drop, getElem_tabRowList]
        have hprev_mem : (t - 1, j₀) ∈ compDiagramList γ :=
          mem_compDiagramList.mpr ⟨by omega, by dsimp; omega⟩
        have hle_bad : U.1 t j₀ ≤ U.1 (t - 1) j₀ :=
          hbc.2.2.elim (fun hno ↦ absurd hprev_mem hno) id
        have hstep1 : U.1 t a ≤ U.1 t j₀ := U.1.row_weak_of_le (by omega) hbc.1
        have hstep2 : U.1 (t - 1) j₀ ≤ U.1 (t - 1) (j₀ + b) :=
          U.1.row_weak_of_le (Nat.le_add_right j₀ b)
            (mem_compDiagramList.mpr ⟨by omega, by dsimp; omega⟩)
        exact hstep1.trans (hle_bad.trans hstep2)
      · exact sortedLE_tabRowList _ _)
    (fun i₁ i₂ hi ↦ by
      have col0 (i : Fin γ'.length) : (rows i)[0]'(hlen i ▸ γ'[i].pos) = U.1 i.1 0 := by
        dsimp only [rows]; split_ifs with h1 h2
        · have hl : 0 < ((tabRowList U.1 ⟨t - 1, by omega⟩).take j₀).length := by
            rw [List.length_take, length_tabRowList, Fin.getElem_fin, Nat.min_eq_left hj_prev]
            omega
          rw [List.getElem_append_left hl, List.getElem_take, getElem_tabRowList, h1]
        · have hl : 0 < ((tabRowList U.1 ⟨t, ht⟩).take (j₀ + 1)).length := by
            rw [List.length_take, length_tabRowList, Fin.getElem_fin,
              Nat.min_eq_left (by omega : j₀ + 1 ≤ (γ[t]'ht).val)]; omega
          rw [List.getElem_append_left hl, List.getElem_take, getElem_tabRowList, h2]
        · rw [getElem_tabRowList]
      rw [col0 i₁, col0 i₂]
      exact U.1.firstCol_strict hi (firstCol_mem_compDiagramList (hlenγ ▸ i₂.2)))
    (fun i x hx ↦ by
      dsimp only [rows] at hx; split_ifs at hx with h1 h2
      · rcases List.mem_append.mp hx with h | h
        · exact mem_tabRowList_lt' U _ (List.mem_of_mem_take h)
        · exact mem_tabRowList_lt' U _ (List.mem_of_mem_drop h)
      · rcases List.mem_append.mp hx with h | h
        · exact mem_tabRowList_lt' U _ (List.mem_of_mem_take h)
        · exact mem_tabRowList_lt' U _ (List.mem_of_mem_drop h)
      · exact mem_tabRowList_lt' U _ hx)

theorem thetaTab_entry {γ : List ℕ+} {m : ℕ} (U : BoundedIT m γ) (hbad : ∃ i j, IsBadCell U.1 i j)
    {i j : ℕ} (hi : i < (thetaShapeOf U.1 hbad).length)
    (hj : j < ((thetaShapeOf U.1 hbad)[i]'hi).val) :
    (thetaTab U hbad).1 i j =
      if i = maxBadRow U.1 hbad - 1 then
        if j < minBadCol U.1 hbad then U.1 (maxBadRow U.1 hbad - 1) j
        else U.1 (maxBadRow U.1 hbad) (j + 1)
      else if i = maxBadRow U.1 hbad then
        if j ≤ minBadCol U.1 hbad then U.1 (maxBadRow U.1 hbad) j
        else U.1 (maxBadRow U.1 hbad - 1) (j - 1)
      else U.1 i j := by
  have ht1 := one_le_maxBadRow hbad; have ht := maxBadRow_lt hbad
  have hj_lt := minBadCol_lt_row hbad; have hj_prev := minBadCol_le_prev_row U.1 hbad
  have hlt1 : ((tabRowList U.1 ⟨maxBadRow U.1 hbad - 1, by omega⟩).take (minBadCol U.1 hbad)).length
      = minBadCol U.1 hbad := by
    rw [List.length_take, length_tabRowList, Fin.getElem_fin]; dsimp only
    exact Nat.min_eq_left hj_prev
  have hlt2 : ((tabRowList U.1 ⟨maxBadRow U.1 hbad, ht⟩).take (minBadCol U.1 hbad + 1)).length
      = minBadCol U.1 hbad + 1 := by
    rw [List.length_take, length_tabRowList, Fin.getElem_fin]; dsimp only
    exact Nat.min_eq_left (by omega)
  dsimp only [thetaTab]; rw [mkBoundedITFromRows_entry ⟨i, hi⟩ ⟨j, hj⟩]; dsimp only
  by_cases h1 : i = maxBadRow U.1 hbad - 1
  · simp only [h1, ↓reduceIte]
    by_cases hlt : j < minBadCol U.1 hbad
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem_append_left (hlt1.symm ▸ hlt), List.getElem_take, getElem_tabRowList]
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem_append_right (by omega : _ ≤ j), List.getElem_drop, getElem_tabRowList]
      dsimp only; rw [hlt1]; exact congrArg (U.1 (maxBadRow U.1 hbad)) (by omega)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i = maxBadRow U.1 hbad
    · simp only [h2, ↓reduceIte]
      by_cases hle : j ≤ minBadCol U.1 hbad
      · simp only [hle, ↓reduceIte]
        rw [List.getElem_append_left (by omega : j < _), List.getElem_take, getElem_tabRowList]
      · simp only [hle, ↓reduceIte]
        rw [List.getElem_append_right (by omega : _ ≤ j), List.getElem_drop, getElem_tabRowList]
        dsimp only; rw [hlt2]; exact congrArg (U.1 (maxBadRow U.1 hbad - 1)) (by omega)
    · simp only [h2, ↓reduceIte]; rw [getElem_tabRowList]

theorem content_thetaTab {γ : List ℕ+} {m : ℕ} (U : BoundedIT m γ)
    (hbad : ∃ i j, IsBadCell U.1 i j) : (thetaTab U hbad).1.content = U.1.content := by
  ext c; set U' := thetaTab U hbad
  have ht1 := one_le_maxBadRow hbad; have ht := maxBadRow_lt hbad
  have hlen : (thetaShapeOf U.1 hbad).length = γ.length := length_thetaShape ..
  rw [content_eq_sum_count_tabRowList, content_eq_sum_count_tabRowList,
    Fintype.sum_equiv (finCongr hlen) (fun i ↦ (tabRowList U'.1 i).count c)
      (fun i : Fin γ.length ↦ (tabRowList U'.1 ⟨i.1, hlen.symm ▸ i.2⟩).count c) (fun _ ↦ rfl)]
  let r₁ : Fin γ.length := ⟨maxBadRow U.1 hbad - 1, by omega⟩
  let r₂ : Fin γ.length := ⟨maxBadRow U.1 hbad, ht⟩
  have hne : r₂ ≠ r₁ := Fin.ne_of_val_ne (by dsimp [r₁, r₂]; omega)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₂⟩),
    ← Finset.add_sum_erase Finset.univ (fun i : Fin γ.length ↦ (tabRowList U.1 i).count c)
      (Finset.mem_univ r₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₂⟩)]
  have hrest :
      ∑ i ∈ (Finset.univ.erase r₁).erase r₂, (tabRowList U'.1 ⟨i.1, hlen.symm ▸ i.2⟩).count c =
        ∑ i ∈ (Finset.univ.erase r₁).erase r₂, (tabRowList U.1 i).count c :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi2 : i.1 ≠ maxBadRow U.1 hbad := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
      have hi1 : i.1 ≠ maxBadRow U.1 hbad - 1 :=
        Fin.val_ne_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))
      dsimp only [U', thetaTab]
      rw [tabRowList_mkBoundedITFromRows, ite_eq_right hi1, ite_eq_right hi2]
  rw [hrest]; dsimp only [U', thetaTab]
  rw [tabRowList_mkBoundedITFromRows, tabRowList_mkBoundedITFromRows]
  have hne_t : maxBadRow U.1 hbad ≠ maxBadRow U.1 hbad - 1 := by omega
  simp only [r₁, r₂, ↓reduceIte, hne_t, List.count_append]
  have hsplit1 :
      ((tabRowList U.1 ⟨maxBadRow U.1 hbad - 1, by omega⟩).take (minBadCol U.1 hbad)).count c +
        ((tabRowList U.1 ⟨maxBadRow U.1 hbad - 1, by omega⟩).drop (minBadCol U.1 hbad)).count c =
        (tabRowList U.1 ⟨maxBadRow U.1 hbad - 1, by omega⟩).count c := by
    rw [← List.count_append, List.take_append_drop]
  have hsplit2 :
      ((tabRowList U.1 ⟨maxBadRow U.1 hbad, ht⟩).take (minBadCol U.1 hbad + 1)).count c +
        ((tabRowList U.1 ⟨maxBadRow U.1 hbad, ht⟩).drop (minBadCol U.1 hbad + 1)).count c =
        (tabRowList U.1 ⟨maxBadRow U.1 hbad, ht⟩).count c := by
    rw [← List.count_append, List.take_append_drop]
  omega

theorem thetaTab_badCell_preserved {γ : List ℕ+} {m : ℕ} (U : BoundedIT m γ)
    (hbad : ∃ i j, IsBadCell U.1 i j) :
    let U' := thetaTab U hbad
    IsBadCell U'.1 (maxBadRow U.1 hbad) (minBadCol U.1 hbad) ∧
      (∀ i j, j < minBadCol U.1 hbad → ¬ IsBadCell U'.1 i j) ∧
      (∀ i, maxBadRow U.1 hbad < i → ¬ IsBadCell U'.1 i (minBadCol U.1 hbad)) := by
  intro U'
  set j₀ := minBadCol U.1 hbad; set t := maxBadRow U.1 hbad
  have ht1 : 1 ≤ t := one_le_maxBadRow hbad; have ht : t < γ.length := maxBadRow_lt hbad
  have hj1 : 1 ≤ j₀ := one_le_minBadCol U.1 hbad
  have hj_lt : j₀ < (γ[t]'ht).val := minBadCol_lt_row hbad
  have hj_prev : j₀ ≤ (γ[t - 1]'(by omega)).val := minBadCol_le_prev_row U.1 hbad
  let γ' := thetaShapeOf U.1 hbad
  have hlen : γ'.length = γ.length := length_thetaShape ..
  have ht_lt' : t < γ'.length := by omega
  have ht_mem' : (t, j₀) ∈ compDiagramList γ' := by
    refine mem_compDiagramList.mpr ⟨ht_lt', ?_⟩
    dsimp only [γ', thetaShapeOf]
    rw [val_getElem_thetaShape, ite_eq_right (by omega), ite_eq_left rfl]
    exact Nat.lt_succ_of_le hj_prev
  refine ⟨⟨ht_mem', ht1, ?_⟩, ?_, ?_⟩
  · by_cases hpm : (t - 1, j₀) ∈ compDiagramList γ'
    · right
      rcases mem_compDiagramList.mp hpm with ⟨hp1, hp2⟩
      dsimp only [γ', thetaShapeOf] at hp2; rw [val_getElem_thetaShape, ite_eq_left rfl] at hp2
      rw [thetaTab_entry U hbad ht_lt' (mem_compDiagramList.mp ht_mem').2,
        ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left le_rfl,
        thetaTab_entry U hbad hp1 (mem_compDiagramList.mp hpm).2,
        ite_eq_left rfl, ite_eq_right (lt_irrefl j₀)]
      exact U.1.row_weak (Nat.lt_succ_self j₀) (mem_compDiagramList.mpr ⟨ht, by dsimp; omega⟩)
    · exact Or.inl hpm
  · intro i j hj hbad'
    have hmem_iff (r : ℕ) : (r, j) ∈ compDiagramList γ' ↔ (r, j) ∈ compDiagramList γ := by
      simp only [mem_compDiagramList, hlen]; constructor <;> rintro ⟨hr, hjr⟩ <;> refine ⟨hr, ?_⟩
      · dsimp only [γ', thetaShapeOf] at hjr; rw [val_getElem_thetaShape] at hjr
        by_cases h1 : r = t - 1
        · subst h1; omega
        · by_cases h2 : r = t
          · subst h2; omega
          · rwa [ite_eq_right h1, ite_eq_right h2] at hjr
      · dsimp only [γ', thetaShapeOf]; rw [val_getElem_thetaShape]
        by_cases h1 : r = t - 1
        · rw [ite_eq_left h1]; exact Nat.lt_sub_of_add_lt (by omega : j + 1 < (γ[t]'ht).val)
        · by_cases h2 : r = t
          · rw [ite_eq_right h1, ite_eq_left h2]
            exact Nat.lt_succ_of_lt (lt_of_lt_of_le hj hj_prev)
          · rw [ite_eq_right h1, ite_eq_right h2]; exact hjr
    have hentry (r : ℕ) (hr : (r, j) ∈ compDiagramList γ') : U'.1 r j = U.1 r j := by
      rcases mem_compDiagramList.mp hr with ⟨hr1, hr2⟩
      rw [thetaTab_entry U hbad hr1 hr2]
      by_cases h1 : r = t - 1
      · rw [ite_eq_left h1, ite_eq_left hj, h1]
      · by_cases h2 : r = t
        · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left hj.le, h2]
        · rw [ite_eq_right h1, ite_eq_right h2]
    rcases hbad' with ⟨hij', hi1, hno' | hle'⟩
    · exact not_isBadCell_of_lt_minBadCol hbad hj
        ⟨(hmem_iff i).mp hij', hi1, Or.inl fun h ↦ hno' ((hmem_iff (i - 1)).mpr h)⟩
    · by_cases hpm' : (i - 1, j) ∈ compDiagramList γ'
      · rw [hentry i hij', hentry (i - 1) hpm'] at hle'
        exact not_isBadCell_of_lt_minBadCol hbad hj ⟨(hmem_iff i).mp hij', hi1, Or.inr hle'⟩
      · exact not_isBadCell_of_lt_minBadCol hbad hj
          ⟨(hmem_iff i).mp hij', hi1, Or.inl fun h ↦ hpm' ((hmem_iff (i - 1)).mpr h)⟩
  · intro i hi hbad'
    rcases hbad' with ⟨hij', hi1, hdisj'⟩
    have hi_ne1 : i ≠ t - 1 := by omega
    have hi_ne2 : i ≠ t := by omega
    have hij : (i, j₀) ∈ compDiagramList γ := by
      rcases mem_compDiagramList.mp hij' with ⟨h1, h2⟩
      dsimp only [γ', thetaShapeOf] at h2
      rw [val_getElem_thetaShape, ite_eq_right hi_ne1, ite_eq_right hi_ne2] at h2
      exact mem_compDiagramList.mpr ⟨hlen ▸ h1, h2⟩
    have hUi : U'.1 i j₀ = U.1 i j₀ := by
      rcases mem_compDiagramList.mp hij' with ⟨h1, h2⟩
      rw [thetaTab_entry U hbad h1 h2, ite_eq_right hi_ne1, ite_eq_right hi_ne2]
    rcases eq_or_lt_of_le (show t + 1 ≤ i by omega) with rfl | hgt
    · have hsub : t + 1 - 1 = t := Nat.add_sub_cancel t 1
      rw [hsub] at hdisj'
      rcases hdisj' with hno' | hle'
      · exact hno' ht_mem'
      · rw [hUi, thetaTab_entry U hbad ht_lt' (mem_compDiagramList.mp ht_mem').2,
          ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left le_rfl] at hle'
        exact not_isBadCell_of_gt_maxBadRow hbad hi ⟨hij, hi1, Or.inr (by rwa [hsub])⟩
    · have hp_ne1 : i - 1 ≠ t - 1 := by omega
      have hp_ne2 : i - 1 ≠ t := by omega
      have hpm_iff : (i - 1, j₀) ∈ compDiagramList γ' ↔ (i - 1, j₀) ∈ compDiagramList γ := by
        simp only [mem_compDiagramList, hlen]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
        · dsimp only [γ', thetaShapeOf] at h2
          rwa [val_getElem_thetaShape, ite_eq_right hp_ne1, ite_eq_right hp_ne2] at h2
        · dsimp only [γ', thetaShapeOf]
          rwa [val_getElem_thetaShape, ite_eq_right hp_ne1, ite_eq_right hp_ne2]
      rcases hdisj' with hno' | hle'
      · exact not_isBadCell_of_gt_maxBadRow hbad hi
          ⟨hij, hi1, Or.inl fun h ↦ hno' (hpm_iff.mpr h)⟩
      · by_cases hpm' : (i - 1, j₀) ∈ compDiagramList γ'
        · rcases mem_compDiagramList.mp hpm' with ⟨p1, p2⟩
          rw [hUi, thetaTab_entry U hbad p1 p2, ite_eq_right hp_ne1, ite_eq_right hp_ne2] at hle'
          exact not_isBadCell_of_gt_maxBadRow hbad hi ⟨hij, hi1, Or.inr hle'⟩
        · exact not_isBadCell_of_gt_maxBadRow hbad hi
            ⟨hij, hi1, Or.inl fun h ↦ hpm' (hpm_iff.mpr h)⟩

/-- THC transition $V \mapsto V'$ of `alg:Bad-Involution` of shape `thetaShape γ t ht1 ht ht2`
with permutation $\mathrm{perm}(V) \cdot s_{t - 1}$. -/
def thetaTHC {γ : List ℕ+} (V : THC γ) (t : ℕ) (ht1 : 1 ≤ t) (ht : t < γ.length)
    (ht2 : 2 ≤ (γ[t]'ht).val) : THC (thetaShape γ t ht1 ht ht2) :=
  permToTHC _ (Equiv.permCongr (finCongr (length_thetaShape γ t ht1 ht ht2).symm)
    (V.perm * Equiv.swap (⟨t - 1, by omega⟩ : Fin γ.length) ⟨t, ht⟩))

theorem thetaTHC_perm_eq {γ : List ℕ+} (V : THC γ) (t : ℕ) (ht1 : 1 ≤ t) (ht : t < γ.length)
    (ht2 : 2 ≤ (γ[t]'ht).val) (i : Fin (thetaShape γ t ht1 ht ht2).length) :
    ((thetaTHC V t ht1 ht ht2).perm i : ℕ) =
      ((V.perm * Equiv.swap (⟨t - 1, by omega⟩ : Fin γ.length) ⟨t, ht⟩)
        ⟨i.1, (length_thetaShape γ t ht1 ht ht2) ▸ i.2⟩ : ℕ) := by
  dsimp [thetaTHC]; rw [perm_permToTHC]; rfl

private lemma flattenIntList_perm {l₁ l₂ : List ℤ} (h : l₁.Perm l₂) :
    (NSym.flattenIntList l₁).Perm (NSym.flattenIntList l₂) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih =>
    by_cases hx : 0 < x
    · rw [NSym.flattenIntList_cons_pos hx, NSym.flattenIntList_cons_pos hx]
      exact List.Perm.cons _ ih
    · rw [NSym.flattenIntList_cons_nonpos (not_lt.mp hx),
        NSym.flattenIntList_cons_nonpos (not_lt.mp hx)]; exact ih
  | swap x y l =>
    by_cases hx : 0 < x <;> by_cases hy : 0 < y
    · simp only [NSym.flattenIntList_cons_pos hx, NSym.flattenIntList_cons_pos hy]
      exact List.Perm.swap _ _ _
    · simp only [NSym.flattenIntList_cons_pos hx, NSym.flattenIntList_cons_nonpos (not_lt.mp hy)]
      exact List.Perm.refl _
    · simp only [NSym.flattenIntList_cons_nonpos (not_lt.mp hx), NSym.flattenIntList_cons_pos hy]
      exact List.Perm.refl _
    · simp only [NSym.flattenIntList_cons_nonpos (not_lt.mp hx),
        NSym.flattenIntList_cons_nonpos (not_lt.mp hy)]
      exact List.Perm.refl _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma perm_ofFn_comp {α : Type*} {ℓ : ℕ} (f : Fin ℓ → α) (σ : Equiv.Perm (Fin ℓ)) :
    (List.ofFn (f ∘ σ)).Perm (List.ofFn f) := by
  rw [← Multiset.coe_eq_coe]
  simp only [List.ofFn_eq_map, ← Multiset.map_coe]
  change Finset.univ.val.map (f ∘ σ) = Finset.univ.val.map f
  rw [← Multiset.map_map]
  have hmap : Finset.univ.map σ.toEmbedding = Finset.univ := Finset.ext fun x ↦ by simp
  rw [show Finset.univ.val.map σ = (Finset.univ.map σ.toEmbedding).val from rfl, hmap]

/-- The $\Delta$-sequence of `thetaTHC V t ...` swaps entries `t - 1` and `t` of `V.delta`,
preserving nonnegativity and `(decComp content).parts`, and reversing sign. -/
theorem thetaTHC_delta_and_sgn {γ : List ℕ+} (V : THC γ) (t : ℕ) (ht1 : 1 ≤ t) (ht : t < γ.length)
    (ht2 : 2 ≤ (γ[t]'ht).val) :
    let V' := thetaTHC V t ht1 ht ht2
    (∀ i, V'.delta i =
      V.delta (Equiv.swap (⟨t - 1, by omega⟩ : Fin γ.length) ⟨t, ht⟩
        ⟨i.1, (length_thetaShape γ t ht1 ht ht2) ▸ i.2⟩)) ∧
      (decComp V'.content).parts = (decComp V.content).parts ∧
      V'.sgn = -V.sgn := by
  intro V'
  have hlen : (thetaShape γ t ht1 ht ht2).length = γ.length := length_thetaShape ..
  let sw : Equiv.Perm (Fin γ.length) := Equiv.swap ⟨t - 1, by omega⟩ ⟨t, ht⟩
  have hdelta (i : Fin (thetaShape γ t ht1 ht ht2).length) :
      V'.delta i = V.delta (sw ⟨i.1, hlen ▸ i.2⟩) := by
    rw [V'.delta_eq, thetaTHC_perm_eq, Equiv.Perm.mul_apply, V.delta_eq]
    simp only [Fin.getElem_fin, val_getElem_thetaShape]
    by_cases h1 : i.1 = t - 1
    · rw [ite_eq_left h1, show (⟨i.1, hlen ▸ i.2⟩ : Fin γ.length) = ⟨t - 1, by omega⟩ from
        Fin.ext h1, Equiv.swap_apply_left]; dsimp; omega
    · rw [ite_eq_right h1]; by_cases h2 : i.1 = t
      · rw [ite_eq_left h2, show (⟨i.1, hlen ▸ i.2⟩ : Fin γ.length) = ⟨t, ht⟩ from Fin.ext h2,
          Equiv.swap_apply_right]; dsimp; omega
      · rw [ite_eq_right h2, Equiv.swap_apply_of_ne_of_ne
          (Fin.ne_of_val_ne h1) (Fin.ne_of_val_ne h2)]
  refine ⟨hdelta, ?_, ?_⟩
  · have hlist : (List.ofFn V'.delta).Perm (List.ofFn V.delta) := by
      have heq : List.ofFn V'.delta = List.ofFn (V.delta ∘ sw) :=
        List.ext_getElem (by simp [hlen]) fun j hj1 _ ↦ by
          rw [List.getElem_ofFn, List.getElem_ofFn]; exact hdelta ⟨j, by simpa using hj1⟩
      rw [heq]; exact perm_ofFn_comp V.delta sw
    have hcont : V'.content.Perm V.content := by
      rw [TunnelHookCovering.content_def, TunnelHookCovering.content_def,
        NSym.flattenIntSeq_def, NSym.flattenIntSeq_def]
      exact flattenIntList_perm hlist
    rw [decComp_parts, decComp_parts, Multiset.coe_eq_coe]; exact hcont.map PNat.val
  · rw [V'.sgn_eq, V.sgn_eq]; dsimp [V', thetaTHC]
    rw [perm_permToTHC, Equiv.Perm.sign_permCongr, map_mul,
      Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by dsimp; omega))]; simp

/-- Active step of `alg:Bad-Involution` on any pair `p` whose tableau has a bad cell. -/
def thetaStep {n m : ℕ} (p : WeightedTHCITPair n m) (hbad : ∃ i j, IsBadCell p.2.2.1 i j) :
    WeightedTHCITPair n m :=
  ⟨⟨thetaShapeOf p.2.2.1 hbad,
      NSym.mem_compsOfWeight_iff.mpr ((compWeight_thetaShape ..).trans
        (NSym.mem_compsOfWeight_iff.mp p.1.2))⟩,
    thetaTHC p.2.1 (maxBadRow p.2.2.1 hbad) (one_le_maxBadRow hbad) (maxBadRow_lt hbad)
      (two_le_row_maxBadRow hbad),
    thetaTab p.2.2 hbad⟩

theorem thetaStep_def {n m : ℕ} (p : WeightedTHCITPair n m)
    (hbad : ∃ i j, IsBadCell p.2.2.1 i j) :
    thetaStep p hbad =
      ⟨⟨thetaShapeOf p.2.2.1 hbad,
          NSym.mem_compsOfWeight_iff.mpr ((compWeight_thetaShape ..).trans
            (NSym.mem_compsOfWeight_iff.mp p.1.2))⟩,
        thetaTHC p.2.1 (maxBadRow p.2.2.1 hbad) (one_le_maxBadRow hbad) (maxBadRow_lt hbad)
          (two_le_row_maxBadRow hbad),
        thetaTab p.2.2 hbad⟩ := by rfl

private lemma getElem_val_eq_of_eq {γ₁ γ₂ : List ℕ+} (h : γ₁ = γ₂) {i : ℕ} (hi : i < γ₁.length) :
    (γ₁[i]'hi).val = (γ₂[i]'(h ▸ hi)).val := by subst h; rfl

private theorem thetaStep_involutive {n m : ℕ} (p : WeightedTHCITPair n m)
    (hbad : ∃ i j, IsBadCell p.2.2.1 i j)
    (hbad' : ∃ i j, IsBadCell (thetaStep p hbad).2.2.1 i j) :
    thetaStep (thetaStep p hbad) hbad' = p := by
  rcases p with ⟨⟨γ, hγ⟩, V, U⟩
  dsimp only [thetaStep] at hbad hbad' ⊢
  set j₀ := minBadCol U.1 hbad; set t := maxBadRow U.1 hbad
  have ht1 : 1 ≤ t := one_le_maxBadRow hbad; have ht : t < γ.length := maxBadRow_lt hbad
  have hj1 : 1 ≤ j₀ := one_le_minBadCol U.1 hbad
  have hj_lt : j₀ < (γ[t]'ht).val := minBadCol_lt_row hbad
  have ht2 : 2 ≤ (γ[t]'ht).val := two_le_row_maxBadRow hbad
  have hj_prev : j₀ ≤ (γ[t - 1]'(by omega)).val := minBadCol_le_prev_row U.1 hbad
  set γ' := thetaShapeOf U.1 hbad
  have hlen' : γ'.length = γ.length := length_thetaShape ..
  set U' := thetaTab U hbad
  have hpres := thetaTab_badCell_preserved U hbad
  have hj₀' : minBadCol U'.1 hbad' = j₀ := minBadCol_eq_of_spec hbad' ⟨t, hpres.1⟩ hpres.2.1
  have ht' : maxBadRow U'.1 hbad' = t :=
    maxBadRow_eq_of_spec hbad' (hj₀'.symm ▸ hpres.1) fun i hi ↦ hj₀'.symm ▸ hpres.2.2 i hi
  have hsh : thetaShapeOf U'.1 hbad' = γ := by
    refine List.ext_getElem (by simp) fun a ha1 ha2 ↦ PNat.eq ?_
    dsimp only [thetaShapeOf]; rw [val_getElem_thetaShape]; simp only [ht']
    by_cases h1 : a = t - 1
    · rw [ite_eq_left h1, val_getElem_thetaShape, ite_eq_right (by omega), ite_eq_left rfl]
      subst h1; dsimp only [t]; omega
    · rw [ite_eq_right h1]; by_cases h2 : a = t
      · rw [ite_eq_left h2, val_getElem_thetaShape, ite_eq_left rfl]
        simp only [h2, t] at *; omega
      · rw [ite_eq_right h2, val_getElem_thetaShape, ite_eq_right h1, ite_eq_right h2]
  refine weightedPair_ext hsh (fun i₁ i₂ hi12 ↦ ?_) (fun i₁ j ↦ ?_)
  · dsimp only at i₁ i₂ ⊢
    rw [thetaTHC_perm_eq, Equiv.Perm.mul_apply, thetaTHC_perm_eq, Equiv.Perm.mul_apply]
    have hi1γ' : i₁.1 < γ'.length := by simpa [U', γ'] using i₁.2
    have hsw :
        (Equiv.swap (⟨maxBadRow U'.1 hbad' - 1, by omega⟩ : Fin γ'.length)
            ⟨maxBadRow U'.1 hbad', by omega⟩ ⟨i₁.1, hi1γ'⟩ : ℕ) =
          (Equiv.swap (⟨t - 1, by omega⟩ : Fin γ.length) ⟨t, ht⟩ i₂ : ℕ) := by
      simp only [ht']
      by_cases h1 : i₁.1 = t - 1
      · have hi2 : i₂ = ⟨t - 1, by omega⟩ := Fin.ext (hi12.symm.trans h1)
        rw [show (⟨i₁.1, hi1γ'⟩ : Fin γ'.length) = ⟨t - 1, by omega⟩ from Fin.ext h1,
          Equiv.swap_apply_left, hi2, Equiv.swap_apply_left]
      · by_cases h2 : i₁.1 = t
        · have hi2 : i₂ = ⟨t, ht⟩ := Fin.ext (hi12.symm.trans h2)
          rw [show (⟨i₁.1, hi1γ'⟩ : Fin γ'.length) = ⟨t, by omega⟩ from Fin.ext h2,
            Equiv.swap_apply_right, hi2, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne h1) (Fin.ne_of_val_ne h2),
            Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (hi12 ▸ h1))
              (Fin.ne_of_val_ne (hi12 ▸ h2))]
          exact hi12
    have hfin : (⟨(Equiv.swap (⟨maxBadRow U'.1 hbad' - 1, by omega⟩ : Fin γ'.length)
          ⟨maxBadRow U'.1 hbad', by omega⟩ ⟨i₁.1, hi1γ'⟩ : ℕ),
          by omega⟩ : Fin γ.length) =
        Equiv.swap (⟨t - 1, by omega⟩ : Fin γ.length) ⟨t, ht⟩ i₂ := Fin.ext hsw
    rw [hfin, Equiv.swap_apply_self]
  · dsimp only at i₁ j ⊢
    rw [thetaTab_entry U' hbad' i₁.2 j.2]; simp only [ht', hj₀']
    have hi1γ : i₁.1 < γ.length := by simpa [U', γ'] using i₁.2
    have hlen_sh : (thetaShapeOf U.1 hbad).length = γ.length := hlen'
    have hj_orig : j.1 < (γ[i₁.1]'hi1γ).val := by
      have h := j.2; dsimp only [Fin.getElem_fin] at h; simpa [U', hsh] using h
    by_cases h1 : i₁.1 = t - 1
    · rw [ite_eq_left h1]; by_cases hjl : j.1 < j₀
      · rw [ite_eq_left hjl, thetaTab_entry U hbad (by omega) (by
            dsimp only [thetaShapeOf]; rw [val_getElem_thetaShape, ite_eq_left rfl]
            dsimp only [t] at *; omega),
          ite_eq_left rfl, ite_eq_left hjl, h1]
      · rw [ite_eq_right hjl, thetaTab_entry U hbad (by omega) (by
            dsimp only [thetaShapeOf]
            rw [val_getElem_thetaShape, ite_eq_right (by omega), ite_eq_left rfl]
            have : j.1 < (γ[t - 1]'(by omega)).val := by simpa [h1] using hj_orig
            dsimp only [t] at *; omega),
          ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
          Nat.add_sub_cancel, h1]
    · rw [ite_eq_right h1]; by_cases h2 : i₁.1 = t
      · rw [ite_eq_left h2]; by_cases hjl : j.1 ≤ j₀
        · rw [ite_eq_left hjl, thetaTab_entry U hbad (by omega) (by
              dsimp only [thetaShapeOf]
              rw [val_getElem_thetaShape, ite_eq_right (by omega), ite_eq_left rfl]
              dsimp only [t] at *; omega),
            ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left hjl, h2]
        · rw [ite_eq_right hjl, thetaTab_entry U hbad (by omega) (by
              dsimp only [thetaShapeOf]; rw [val_getElem_thetaShape, ite_eq_left rfl]
              have : j.1 < (γ[t]'ht).val := by simpa [h2] using hj_orig
              dsimp only [t] at *; omega),
            ite_eq_left rfl, ite_eq_right (by omega), Nat.sub_add_cancel (by omega), h2]
      · rw [ite_eq_right h2, thetaTab_entry U hbad (by omega) (by
            dsimp only [thetaShapeOf]
            rw [val_getElem_thetaShape, ite_eq_right h1, ite_eq_right h2]; exact hj_orig),
          ite_eq_right h1, ite_eq_right h2]

/-- Every element of $E_{\lambda,\mu} \setminus D_{\lambda,\mu}$ has at least one bad cell. -/
theorem exists_badCell_of_mem_sdiff {n : ℕ} {lam mu : n.Partition}
    {p : WeightedTHCITPair n (partitionToComp mu).length}
    (hp : p ∈ pairSetSymBig lam mu \ pairSetSym lam mu) :
    ∃ i j, IsBadCell p.2.2.1 i j := by
  rcases Finset.mem_sdiff.mp hp with ⟨hpE, hpD⟩
  by_contra hno; push Not at hno; exact hpD (mem_pairSetSym.mpr ⟨hpE, hno⟩)

/-- The bad-cell involution $\theta_{\lambda,\mu}$ (`alg:Bad-Involution`) on
$E_{\lambda,\mu} \setminus D_{\lambda,\mu}$, extended as the identity outside. -/
noncomputable def theta {n : ℕ} (lam mu : n.Partition)
    (p : WeightedTHCITPair n (partitionToComp mu).length) :
    WeightedTHCITPair n (partitionToComp mu).length := by
  classical
  exact if hp : p ∈ pairSetSymBig lam mu \ pairSetSym lam mu then
    thetaStep p (exists_badCell_of_mem_sdiff hp)
  else p

theorem theta_of_mem {n : ℕ} {lam mu : n.Partition}
    {p : WeightedTHCITPair n (partitionToComp mu).length}
    (hp : p ∈ pairSetSymBig lam mu \ pairSetSym lam mu) :
    theta lam mu p = thetaStep p (exists_badCell_of_mem_sdiff hp) := by
  classical exact dite_eq_left hp

theorem theta_of_notMem {n : ℕ} {lam mu : n.Partition}
    {p : WeightedTHCITPair n (partitionToComp mu).length}
    (hp : p ∉ pairSetSymBig lam mu \ pairSetSym lam mu) :
    theta lam mu p = p := by
  classical exact dite_eq_right hp

/-- Well-definedness of $\theta_{\lambda,\mu}$: maps $E_{\lambda,\mu} \setminus D_{\lambda,\mu}$
into itself. -/
theorem theta_mem_sdiff {n : ℕ} {lam mu : n.Partition}
    {p : WeightedTHCITPair n (partitionToComp mu).length}
    (hp : p ∈ pairSetSymBig lam mu \ pairSetSym lam mu) :
    theta lam mu p ∈ pairSetSymBig lam mu \ pairSetSym lam mu := by
  rw [theta_of_mem hp]
  rcases mem_pairSetSymBig.mp (Finset.mem_sdiff.mp hp).1 with ⟨hδ, hdec, hS⟩
  have hbad := exists_badCell_of_mem_sdiff hp
  have hV := thetaTHC_delta_and_sgn p.2.1 (maxBadRow p.2.2.1 hbad)
    (one_le_maxBadRow hbad) (maxBadRow_lt hbad) (two_le_row_maxBadRow hbad)
  have hU := content_thetaTab p.2.2 hbad
  have hbad' := (thetaTab_badCell_preserved p.2.2 hbad).1
  refine Finset.mem_sdiff.mpr ⟨mem_pairSetSymBig.mpr ⟨?_, hV.2.1.trans hdec, ?_⟩, ?_⟩
  · intro i; dsimp only [thetaStep]; rw [hV.1 i]; exact hδ _
  · exact mem_itFinset.mpr fun c ↦ by dsimp only [thetaStep]; rw [hU]; exact mem_itFinset.mp hS c
  · intro hD; exact (mem_pairSetSym.mp hD).2 _ _ hbad'

/-- Involutivity of $\theta_{\lambda,\mu}$. -/
theorem theta_involutive {n : ℕ} (lam mu : n.Partition) :
    Function.Involutive (theta lam mu) := by
  intro p
  by_cases hp : p ∈ pairSetSymBig lam mu \ pairSetSym lam mu
  · have hp' : theta lam mu p ∈ pairSetSymBig lam mu \ pairSetSym lam mu := theta_mem_sdiff hp
    rw [theta_of_mem hp']; simp only [theta_of_mem hp]
    exact thetaStep_involutive p (exists_badCell_of_mem_sdiff hp) _
  · rw [theta_of_notMem hp, theta_of_notMem hp]

/-- Sign reversal of $\theta_{\lambda,\mu}$ on $E_{\lambda,\mu} \setminus D_{\lambda,\mu}$. -/
theorem theta_sgn {n : ℕ} {lam mu : n.Partition}
    {p : WeightedTHCITPair n (partitionToComp mu).length}
    (hp : p ∈ pairSetSymBig lam mu \ pairSetSym lam mu) :
    (theta lam mu p).2.1.sgn = -p.2.1.sgn := by
  rw [theta_of_mem hp]
  have hbad := exists_badCell_of_mem_sdiff hp
  exact (thetaTHC_delta_and_sgn p.2.1 (maxBadRow p.2.2.1 hbad)
    (one_le_maxBadRow hbad) (maxBadRow_lt hbad) (two_le_row_maxBadRow hbad)).2.2

end ThetaInvolution

end Papers.arxiv_2511_18156
