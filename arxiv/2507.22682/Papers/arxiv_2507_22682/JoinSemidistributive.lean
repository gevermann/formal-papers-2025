module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Adaricheva, A. Mata, S. Silberger, A.
   Zamojska-Dzienio, "Conjecture on Maximal Sublattices of Finite Semidistributive Lattices and
   Beyond", arXiv:2507.22682 (v3), https://arxiv.org/abs/2507.22682, DOI:
   https://doi.org/10.46298/dmtcs.16374. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22682.Defs
public import Mathlib.Data.Set.Card

/-!
# Maximal Sublattices of Join-Semidistributive and Meet-Semidistributive Lattices

Formalization of Section 4 (`SD_∨` and `SD_∧` lattices) of `arXiv:2507.22682v3`:
1. Existence of strict canonical joinands (`onlyCincanonicalrep2`) and dual strict canonical
   meetands in complements of sublattices, guarded against `⊥` / `⊤` when not in `S`.
2. Finite join-meet characterization of `SD_∨` / `SD_∧`
   (`sup'_inf_eq_of_isJoinSemidistributive`, `inf'_sup_eq_of_isMeetSemidistributive`) and Lemma
   `L++` (`eq_of_forall_choice_sup_eq` and dual `eq_of_forall_choice_inf_eq`).
3. Coatom/atom sublattice-generation theorem `gist` (`mem_latticeClosure_insert_iff_of_isCoatom`
   and dual `mem_latticeClosure_insert_iff_of_isAtom`).
4. `greatestelementinC`: if the complement of a maximal sublattice of a finite `SD_∨` lattice
   has a greatest element, then it is closed under meet and is an interval (dually for `SD_∧`).
5. `coat`: if the complement of a maximal sublattice of a finite `SD_∨` lattice contains a coatom,
   that coatom is greatest in the complement and the complement is an interval (and dually for
   atoms in `SD_∧` lattices).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_22682

/-! ### 1. Strict Canonical Joinands and Meetands (`onlyCincanonicalrep2`) -/

section StrictCanonical

/-- If `S` is a maximal sublattice whose complement has at least two elements, then `⊥ ∈ S`. -/
theorem bot_mem_of_isMaximalSublattice_of_one_lt_ncard {L : Type*} [Lattice L] [OrderBot L]
    {S : Sublattice L} (hS : IsMaximalSublattice S) (hcard : 1 < (complSet S).ncard) :
    (⊥ : L) ∈ S := by
  by_contra hbot
  obtain ⟨y, hyC, hy_ne⟩ := Set.exists_ne_of_one_lt_ncard hcard (⊥ : L)
  let T : Sublattice L := Sublattice.ofIsSublattice (insert (⊥ : L) (S : Set L))
    ⟨S.supClosed.insert_lowerBounds fun _ _ ↦ bot_le,
     S.infClosed.insert_lowerBounds fun _ _ ↦ bot_le⟩
  have hST : S < T := lt_of_le_of_ne (fun _ hx ↦ Set.mem_insert_of_mem _ hx) fun heq ↦
    hbot (by rw [heq]; exact Set.mem_insert _ _)
  have hTy : y ∈ (T : Set L) := by rw [hS.eq_top_of_lt hST]; exact Sublattice.mem_top y
  rcases hTy with rfl | hyS
  · exact hy_ne rfl
  · exact (mem_complSet_iff S y).mp hyC hyS

/-- If `S` is a maximal sublattice whose complement has at least two elements, then `⊤ ∈ S`. -/
theorem top_mem_of_isMaximalSublattice_of_one_lt_ncard {L : Type*} [Lattice L] [OrderTop L]
    {S : Sublattice L} (hS : IsMaximalSublattice S) (hcard : 1 < (complSet S).ncard) :
    (⊤ : L) ∈ S := by
  by_contra htop
  obtain ⟨y, hyC, hy_ne⟩ := Set.exists_ne_of_one_lt_ncard hcard (⊤ : L)
  let T : Sublattice L := Sublattice.ofIsSublattice (insert (⊤ : L) (S : Set L))
    ⟨S.supClosed.insert_upperBounds fun _ _ ↦ le_top,
     S.infClosed.insert_upperBounds fun _ _ ↦ le_top⟩
  have hST : S < T := lt_of_le_of_ne (fun _ hx ↦ Set.mem_insert_of_mem _ hx) fun heq ↦
    htop (by rw [heq]; exact Set.mem_insert _ _)
  have hTy : y ∈ (T : Set L) := by rw [hS.eq_top_of_lt hST]; exact Sublattice.mem_top y
  rcases hTy with rfl | hyS
  · exact hy_ne rfl
  · exact (mem_complSet_iff S y).mp hyC hyS

/-- In a finite `SD_∨` lattice, every non-bottom element outside a sublattice `S` admits a strict
canonical joinand with respect to `complSet S`. -/
theorem exists_strictCanonicalJoinand_of_mem_complSet {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice.IsJoinSemidistributive L] {S : Sublattice L} {x : L}
    (hx : x ∈ complSet S) (hx_bot : x ≠ ⊥) :
    ∃ j : L, IsStrictCanonicalJoinand S j x := by
  classical
  obtain ⟨J, hJ⟩ := Lattice.IsJoinSemidistributive.exists_isCanonicalJoin x
  obtain ⟨hJne, hJsup, -, -⟩ := (Lattice.isCanonicalJoin_def x J).mp hJ
  by_contra! hno
  have hex : ∀ j ∈ J, ∃ s ∈ S, j ≤ s ∧ s ≤ x := fun j hj ↦ by
    have hj_irred : SupIrred j := hJ.supIrred_of_mem (not_isMin_iff_ne_bot.mpr hx_bot) hj
    have hnsub : ¬ Set.Icc j x ⊆ complSet S := fun hsub ↦
      hno j ((isStrictCanonicalJoinand_iff S j x).mpr ⟨hj_irred, ⟨J, hJ, hj⟩, hsub⟩)
    obtain ⟨s, hsI, hsC⟩ := Set.not_subset.mp hnsub
    have hsS : s ∈ S := by
      by_contra hns; exact hsC ((mem_complSet_iff S s).mpr hns)
    exact ⟨s, hsS, hsI.1, hsI.2⟩
  choose s hsS hjs hsx using hex
  let _ : Nonempty ↥J := ⟨⟨hJne.choose, hJne.choose_spec⟩⟩
  let f : ↥J → L := fun j ↦ s j.1 j.2
  have hf_mem : (Finset.univ : Finset ↥J).sup' Finset.univ_nonempty f ∈ S :=
    S.supClosed.finsetSup'_mem Finset.univ_nonempty fun j _ ↦ hsS j.1 j.2
  have hf_eq : (Finset.univ : Finset ↥J).sup' Finset.univ_nonempty f = x := le_antisymm
    (Finset.sup'_le _ _ fun j _ ↦ hsx j.1 j.2)
    (hJsup ▸ Finset.sup'_le hJne id fun j hj ↦
      (hjs j hj).trans (Finset.le_sup' f (Finset.mem_univ ⟨j, hj⟩)))
  exact (mem_complSet_iff S x).mp hx (hf_eq ▸ hf_mem)

/-- Lemma `onlyCincanonicalrep2` when `⊥ ∈ S`. -/
theorem onlyCincanonicalrep2_of_bot_mem {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice.IsJoinSemidistributive L] {S : Sublattice L} (hbot : (⊥ : L) ∈ S) {x : L}
    (hx : x ∈ complSet S) : ∃ j : L, IsStrictCanonicalJoinand S j x :=
  exists_strictCanonicalJoinand_of_mem_complSet hx fun h ↦
    (mem_complSet_iff S x).mp hx (h ▸ hbot)

/-- Lemma `onlyCincanonicalrep2` for a maximal sublattice whose complement has at least two
elements. -/
theorem onlyCincanonicalrep2_of_isMaximalSublattice {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice.IsJoinSemidistributive L] {S : Sublattice L} (hS : IsMaximalSublattice S)
    (hcard : 1 < (complSet S).ncard) {x : L} (hx : x ∈ complSet S) :
    ∃ j : L, IsStrictCanonicalJoinand S j x :=
  onlyCincanonicalrep2_of_bot_mem (bot_mem_of_isMaximalSublattice_of_one_lt_ncard hS hcard) hx

/-- Dual of `exists_strictCanonicalJoinand_of_mem_complSet`: in a finite `SD_∧` lattice, every
non-top element outside `S` admits a strict canonical meetand with respect to `complSet S`. -/
theorem exists_strictCanonicalMeetand_of_mem_complSet {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice.IsMeetSemidistributive L] {S : Sublattice L} {x : L}
    (hx : x ∈ complSet S) (hx_top : x ≠ ⊤) :
    ∃ k : L, IsStrictCanonicalMeetand S k x := by
  have hx' : OrderDual.toDual x ∈ complSet (dualSublattice S) := by
    rw [complSet_dualSublattice]; exact hx
  obtain ⟨j, hj⟩ := exists_strictCanonicalJoinand_of_mem_complSet hx'
    (fun h ↦ hx_top (OrderDual.toDual.injective h))
  exact ⟨OrderDual.ofDual j, (isStrictCanonicalMeetand_iff_toDual S _ x).mpr hj⟩

/-- Dual of `onlyCincanonicalrep2_of_bot_mem` when `⊤ ∈ S`. -/
theorem onlyCincanonicalrep2_dual_of_top_mem {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice.IsMeetSemidistributive L] {S : Sublattice L} (htop : (⊤ : L) ∈ S) {x : L}
    (hx : x ∈ complSet S) : ∃ k : L, IsStrictCanonicalMeetand S k x :=
  exists_strictCanonicalMeetand_of_mem_complSet hx fun h ↦
    (mem_complSet_iff S x).mp hx (h ▸ htop)

/-- Dual of `onlyCincanonicalrep2_of_isMaximalSublattice` for a maximal sublattice whose
complement has at least two elements. -/
theorem onlyCincanonicalrep2_dual_of_isMaximalSublattice {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice.IsMeetSemidistributive L] {S : Sublattice L} (hS : IsMaximalSublattice S)
    (hcard : 1 < (complSet S).ncard) {x : L} (hx : x ∈ complSet S) :
    ∃ k : L, IsStrictCanonicalMeetand S k x :=
  onlyCincanonicalrep2_dual_of_top_mem
    (top_mem_of_isMaximalSublattice_of_one_lt_ncard hS hcard) hx

end StrictCanonical

/-! ### 2. Finite Join-Meet Characterization and Lemma `L++` -/

section LPlusPlus

private theorem toDual_inf'_eq_sup' {L α : Type*} [Lattice L] {A : Finset α} (hA : A.Nonempty)
    (f : α → L) :
    OrderDual.toDual (A.inf' hA f) = A.sup' hA (fun x ↦ OrderDual.toDual (f x)) := by
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s _ hs ih => rw [Finset.inf'_cons hs, Finset.sup'_cons hs]; exact congrArg (_ ⊔ ·) ih

private theorem toDual_sup'_eq_inf' {L α : Type*} [Lattice L] {A : Finset α} (hA : A.Nonempty)
    (f : α → L) :
    OrderDual.toDual (A.sup' hA f) = A.inf' hA (fun x ↦ OrderDual.toDual (f x)) := by
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s _ hs ih => rw [Finset.sup'_cons hs, Finset.inf'_cons hs]; exact congrArg (_ ⊓ ·) ih

/-- Finite join-semidistributivity identity for nonempty finsets. -/
theorem sup'_inf_eq_of_isJoinSemidistributive {L : Type*} [Lattice L]
    [Lattice.IsJoinSemidistributive L] {A B : Finset L} (hA : A.Nonempty) (hB : B.Nonempty)
    {w : L} (hAw : A.sup' hA id = w) (hBw : B.sup' hB id = w) :
    (A ×ˢ B).sup' (hA.product hB) (fun p ↦ p.1 ⊓ p.2) = w :=
  Lattice.IsJoinSemidistributive.sup'_inf_eq_of_sup'_eq hA hB hAw hBw

/-- Finite meet-semidistributivity identity for nonempty finsets. -/
theorem inf'_sup_eq_of_isMeetSemidistributive {L : Type*} [Lattice L]
    [Lattice.IsMeetSemidistributive L] {A B : Finset L} (hA : A.Nonempty) (hB : B.Nonempty)
    {w : L} (hAw : A.inf' hA id = w) (hBw : B.inf' hB id = w) :
    (A ×ˢ B).inf' (hA.product hB) (fun p ↦ p.1 ⊔ p.2) = w :=
  Lattice.IsMeetSemidistributive.inf'_sup_eq_of_inf'_eq hA hB hAw hBw

/-- Equivalence between `IsJoinSemidistributive` and the finite join-meet property. -/
theorem isJoinSemidistributive_iff_sup'_inf_eq {L : Type*} [Lattice L] :
    Lattice.IsJoinSemidistributive L ↔
      ∀ {A B : Finset L} (hA : A.Nonempty) (hB : B.Nonempty) {w : L},
        A.sup' hA id = w → B.sup' hB id = w →
        (A ×ˢ B).sup' (hA.product hB) (fun p ↦ p.1 ⊓ p.2) = w := by
  refine ⟨fun _ _ _ hA hB _ hAw hBw ↦
      Lattice.IsJoinSemidistributive.sup'_inf_eq_of_sup'_eq hA hB hAw hBw,
    fun h ↦ ⟨fun x y z hxyz ↦ ?_⟩⟩
  classical
  have h1 : ({x, y} : Finset L).sup' (Finset.insert_nonempty x {y}) id = x ⊔ y := by simp
  have h2 : ({x, z} : Finset L).sup' (Finset.insert_nonempty x {z}) id = x ⊔ y := by
    simp [hxyz]
  have hprod := h (Finset.insert_nonempty x {y}) (Finset.insert_nonempty x {z}) h1 h2
  refine le_antisymm (sup_le le_sup_left (inf_le_left.trans le_sup_right)) ?_
  rw [← hprod]
  refine Finset.sup'_le _ _ fun ⟨a, b⟩ hp ↦ ?_
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with ⟨rfl | rfl, rfl | rfl⟩ <;> first
    | exact inf_le_left.trans le_sup_left
    | exact inf_le_right.trans le_sup_left
    | exact le_sup_right

/-- Dual equivalence between `IsMeetSemidistributive` and the finite meet-join property. -/
theorem isMeetSemidistributive_iff_inf'_sup_eq {L : Type*} [Lattice L] :
    Lattice.IsMeetSemidistributive L ↔
      ∀ {A B : Finset L} (hA : A.Nonempty) (hB : B.Nonempty) {w : L},
        A.inf' hA id = w → B.inf' hB id = w →
        (A ×ˢ B).inf' (hA.product hB) (fun p ↦ p.1 ⊔ p.2) = w := by
  refine ⟨fun _ _ _ hA hB _ hAw hBw ↦
      Lattice.IsMeetSemidistributive.inf'_sup_eq_of_inf'_eq hA hB hAw hBw,
    fun h ↦ ⟨fun x y z hxyz ↦ ?_⟩⟩
  classical
  have h1 : ({x, y} : Finset L).inf' (Finset.insert_nonempty x {y}) id = x ⊓ y := by simp
  have h2 : ({x, z} : Finset L).inf' (Finset.insert_nonempty x {z}) id = x ⊓ y := by
    simp [hxyz]
  have hprod := h (Finset.insert_nonempty x {y}) (Finset.insert_nonempty x {z}) h1 h2
  refine le_antisymm ?_ (le_inf inf_le_left (inf_le_right.trans le_sup_left))
  rw [← hprod]
  refine Finset.le_inf' _ _ fun ⟨a, b⟩ hp ↦ ?_
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with ⟨rfl | rfl, rfl | rfl⟩ <;> first
    | exact inf_le_left.trans le_sup_left
    | exact inf_le_left.trans le_sup_right
    | exact inf_le_right

/-- Lemma `L++`: in a finite `SD_∨` lattice, if `y = ⋁ i, ⋀ (B i)` and every choice `f i ∈ B i`
has join `⋁ i, f i = z`, then `z = y`. -/
theorem eq_of_forall_choice_sup_eq {L ι : Type*} [Lattice L] [Finite L]
    [Lattice.IsJoinSemidistributive L] [Fintype ι] [Nonempty ι] {B : ι → Finset L}
    (hB : ∀ i, (B i).Nonempty) {y z : L}
    (hy : y = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (B i).inf' (hB i) id))
    (hz : ∀ f : ι → L, (∀ i, f i ∈ B i) → Finset.univ.sup' Finset.univ_nonempty f = z) :
    z = y := by
  classical
  have hy_le : y ≤ z := by
    let f₀ : ι → L := fun i ↦ (hB i).choose
    have hf₀ : ∀ i, f₀ i ∈ B i := fun i ↦ (hB i).choose_spec
    rw [hy, ← hz f₀ hf₀]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact (Finset.inf'_le id (hf₀ i)).trans (Finset.le_sup' f₀ (Finset.mem_univ i))
  suffices hzy : z ≤ y from le_antisymm hzy hy_le
  obtain ⟨W, hW⟩ := Lattice.IsJoinSemidistributive.exists_isCanonicalJoin z
  obtain ⟨hWne, hWsup, -, hWref⟩ := (Lattice.isCanonicalJoin_def z W).mp hW
  rw [← hWsup]
  refine Finset.sup'_le hWne id fun w hw ↦ ?_
  by_contra hnw
  have hnot_all : ∀ i : ι, ∃ a ∈ B i, ¬ w ≤ a := fun i ↦ by
    by_contra! hall
    exact hnw ((Finset.le_inf' (hB i) id hall).trans
      ((Finset.le_sup' (fun j ↦ (B j).inf' (hB j) id) (Finset.mem_univ i)).trans hy.symm.le))
  choose g hgB hng using hnot_all
  let A : Finset L := Finset.univ.image g
  have hAne : A.Nonempty := Finset.univ_nonempty.image g
  have hAsup : A.sup' hAne id = z := by
    rw [Finset.sup'_image]; exact hz g hgB
  obtain ⟨a, haA, hwa⟩ := hWref A hAne hAsup w hw
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp haA
  exact hng i hwa

/-- Dual of Lemma `L++`: in a finite `SD_∧` lattice, if `y = ⋀ i, ⋁ (B i)` and every choice
`f i ∈ B i` has meet `⋀ i, f i = z`, then `z = y`. -/
theorem eq_of_forall_choice_inf_eq {L ι : Type*} [Lattice L] [Finite L]
    [Lattice.IsMeetSemidistributive L] [Fintype ι] [Nonempty ι] {B : ι → Finset L}
    (hB : ∀ i, (B i).Nonempty) {y z : L}
    (hy : y = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (B i).sup' (hB i) id))
    (hz : ∀ f : ι → L, (∀ i, f i ∈ B i) → Finset.univ.inf' Finset.univ_nonempty f = z) :
    z = y := by
  classical
  let B' : ι → Finset Lᵒᵈ := fun i ↦ (B i).map OrderDual.toDual.toEmbedding
  have hB' : ∀ i, (B' i).Nonempty := fun i ↦ (hB i).map
  have hy' : OrderDual.toDual y = Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ (B' i).inf' (hB' i) id) := by
    rw [hy, toDual_inf'_eq_sup']
    refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun i ↦ ?_)
    dsimp only [B']
    rw [Finset.inf'_map]
    exact toDual_sup'_eq_inf' (hB i) id
  have hz' : ∀ f : ι → Lᵒᵈ, (∀ i, f i ∈ B' i) →
      Finset.univ.sup' Finset.univ_nonempty f = OrderDual.toDual z := fun f hf ↦ by
    have hf₀ : ∀ i, OrderDual.ofDual (f i) ∈ B i := fun i ↦ by
      obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp (hf i)
      simpa [← haeq] using ha
    have hinf := congrArg OrderDual.toDual (hz (fun i ↦ OrderDual.ofDual (f i)) hf₀)
    rwa [toDual_inf'_eq_sup'] at hinf
  exact OrderDual.toDual.injective (eq_of_forall_choice_sup_eq hB' hy' hz')

end LPlusPlus

/-! ### 3. Coatom and Atom Sublattice-Generation Lemma (`gist`) -/

section Gist

/-- In a finite `SD_∨` lattice, if a coatom `c` lies outside `supClosure S₀`, then `c` lies
outside `latticeClosure S₀`. -/
theorem not_mem_latticeClosure_of_not_mem_supClosure_of_isCoatom {L : Type*} [Lattice L]
    [BoundedOrder L] [Finite L] [Lattice.IsJoinSemidistributive L] {S₀ : Set L} {c : L}
    (hc : IsCoatom c) (hc_sup : c ∉ supClosure S₀) : c ∉ latticeClosure S₀ := by
  classical
  let T : Set L := supClosure S₀
  have hT_seq : ∀ n : ℕ, c ∉ altSublatticeSeq T n := by
    intro n
    induction n with
    | zero => simpa only [altSublatticeSeq_zero] using hc_sup
    | succ n ih =>
      intro hc_succ
      have hP_sup : SupClosed (altSublatticeSeq T n) := by
        cases n with
        | zero => rw [altSublatticeSeq_zero]; exact supClosed_supClosure
        | succ k => exact supClosed_altSublatticeSeq_succ T k
      rw [altSublatticeSeq_succ] at hc_succ
      obtain ⟨A, hA, hAsub, hAsup⟩ := hc_succ
      have hinf_ex : ∀ i : {u : L // u ∈ A},
          ∃ B : Finset L, ∃ hB : B.Nonempty, (B : Set L) ⊆ altSublatticeSeq T n ∧
            B.inf' hB id = i.1 :=
        fun i ↦ hAsub i.2
      choose B hB hBsub hBeq using hinf_ex
      let _ : Nonempty {u : L // u ∈ A} := ⟨⟨hA.choose, hA.choose_spec⟩⟩
      have hc_eq : c = Finset.univ.sup' Finset.univ_nonempty
          (fun i : {u : L // u ∈ A} ↦ (B i).inf' (hB i) id) := by
        refine le_antisymm ?_ ?_
        · rw [← hAsup]
          refine Finset.sup'_le hA id fun u hu ↦ ?_
          have hiu : (B ⟨u, hu⟩).inf' (hB ⟨u, hu⟩) id = u := hBeq ⟨u, hu⟩
          change u ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun i : {u : L // u ∈ A} ↦ (B i).inf' (hB i) id)
          rw [← hiu]
          exact Finset.le_sup' (fun i : {u : L // u ∈ A} ↦ (B i).inf' (hB i) id)
            (Finset.mem_univ ⟨u, hu⟩)
        · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
          rw [hBeq i, ← hAsup]
          exact Finset.le_sup' id i.2
      have htop_eq : ∀ f : {u : L // u ∈ A} → L, (∀ i, f i ∈ B i) →
          Finset.univ.sup' Finset.univ_nonempty f = ⊤ := fun f hf ↦ by
        let s : L := Finset.univ.sup' Finset.univ_nonempty f
        have hs_mem : s ∈ altSublatticeSeq T n :=
          hP_sup.finsetSup'_mem Finset.univ_nonempty fun i _ ↦ hBsub i (hf i)
        have hcs : c ≤ s := by
          rw [← hAsup]
          refine Finset.sup'_le hA id fun u hu ↦ ?_
          have hiu : (B ⟨u, hu⟩).inf' (hB ⟨u, hu⟩) id = u := hBeq ⟨u, hu⟩
          have h1 : u ≤ f ⟨u, hu⟩ := hiu.symm.le.trans (Finset.inf'_le id (hf ⟨u, hu⟩))
          exact h1.trans (Finset.le_sup' f (Finset.mem_univ ⟨u, hu⟩))
        have hne : s ≠ c := fun h ↦ ih (h ▸ hs_mem)
        exact hc.2 s (lt_of_le_of_ne hcs hne.symm)
      exact hc.1 (eq_of_forall_choice_sup_eq hB hc_eq htop_eq).symm
  intro hc_cl
  have hcT : c ∈ latticeClosure T := latticeClosure_mono subset_supClosure hc_cl
  rw [← iUnion_altSublatticeSeq_eq_latticeClosure T] at hcT
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hcT
  exact hT_seq n hn

/-- Theorem `gist`: for a sublattice `S`, a maximal element `m_star` of `S \ {⊤}`, a coatom
`c > m_star`, and any `d`, we have `c ∈ latticeClosure (insert d S)` iff `m_star ⊔ d = c`. -/
theorem mem_latticeClosure_insert_iff_of_isCoatom {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice.IsJoinSemidistributive L] {S : Sublattice L} {m_star c : L}
    (hm_star : Maximal (fun x ↦ x ∈ S ∧ x ≠ ⊤) m_star) (hc : IsCoatom c)
    (hmc : m_star < c) (d : L) :
    c ∈ latticeClosure (insert d (S : Set L)) ↔ m_star ⊔ d = c := by
  classical
  refine ⟨fun hmem ↦ ?_, fun heq ↦ ?_⟩
  · by_contra hne
    refine not_mem_latticeClosure_of_not_mem_supClosure_of_isCoatom hc ?_ hmem
    rintro ⟨t, ht, hts, htc⟩
    have hc_not_S : c ∉ S := fun hcS ↦
      hmc.not_ge (hm_star.le_of_ge ⟨hcS, hc.1⟩ hmc.le)
    by_cases hdt : d ∈ t
    · let t' : Finset L := t.erase d
      rcases t'.eq_empty_or_nonempty with hemp | ht'
      · have htd : t = {d} := by
          refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun x hx ↦ ?_⟩
          by_contra hxd
          exact Finset.notMem_empty x (hemp ▸ Finset.mem_erase.mpr ⟨hxd, hx⟩)
        have hdc : d = c := by simpa [htd] using htc
        rw [hdc, sup_eq_right.mpr hmc.le] at hne
        exact hne rfl
      · have ht'S : ∀ x ∈ t', x ∈ S := fun x hx ↦ by
          rcases hts (Finset.erase_subset d t hx) with rfl | hxS
          · exact False.elim ((Finset.mem_erase.mp hx).1 rfl)
          · exact hxS
        let m : L := t'.sup' ht' id
        have hmS : m ∈ S := S.supClosed.finsetSup'_mem ht' ht'S
        have hmc_sup : m ⊔ d = c := by
          rw [← htc]
          refine le_antisymm (sup_le ?_ (Finset.le_sup' id hdt))
            (Finset.sup'_le ht id fun x hx ↦ ?_)
          · exact Finset.sup'_le ht' id fun x hx ↦ Finset.le_sup' id (Finset.erase_subset d t hx)
          · by_cases hxd : x = d
            · exact hxd ▸ le_sup_right
            · exact (Finset.le_sup' id (Finset.mem_erase.mpr ⟨hxd, hx⟩)).trans le_sup_left
        have hm_le_c : m ≤ c := hmc_sup ▸ le_sup_left
        have hd_le_c : d ≤ c := hmc_sup ▸ le_sup_right
        have hm_sup_ne : m ⊔ m_star ≠ ⊤ := fun htop ↦
          hc.1 (top_unique (htop ▸ sup_le hm_le_c hmc.le))
        have hm_le_star : m ≤ m_star := le_sup_left.trans
          (hm_star.le_of_ge ⟨S.sup_mem hmS hm_star.prop.1, hm_sup_ne⟩ le_sup_right)
        exact hne (le_antisymm (sup_le hmc.le hd_le_c)
          (hmc_sup ▸ sup_le (hm_le_star.trans le_sup_left) le_sup_right))
    · have htS : ∀ x ∈ t, x ∈ S := fun x hx ↦ by
        rcases hts hx with rfl | hxS
        · exact False.elim (hdt hx)
        · exact hxS
      exact hc_not_S (htc ▸ S.supClosed.finsetSup'_mem ht htS)
  · rw [← heq]
    exact isSublattice_latticeClosure.supClosed
      (subset_latticeClosure (Set.mem_insert_of_mem d hm_star.prop.1))
      (subset_latticeClosure (Set.mem_insert d (S : Set L)))

/-- In `gist`, when `S` is also maximal, `c` is the greatest element of `complSet S`. -/
theorem isGreatest_complSet_of_isCoatom_of_gt {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice.IsJoinSemidistributive L] {S : Sublattice L} (hS : IsMaximalSublattice S)
    {m_star c : L} (hm_star : Maximal (fun x ↦ x ∈ S ∧ x ≠ ⊤) m_star) (hc : IsCoatom c)
    (hmc : m_star < c) : IsGreatest (complSet S) c := by
  refine ⟨(mem_complSet_iff S c).mpr fun hcS ↦ hmc.not_ge (hm_star.le_of_ge ⟨hcS, hc.1⟩ hmc.le),
    fun d hd ↦ ?_⟩
  have huniv := (isMaximalSublattice_iff_latticeClosure_eq_univ S).mp hS |>.2 d
    ((mem_complSet_iff S d).mp hd)
  have hc_cl : c ∈ latticeClosure (insert d (S : Set L)) := by rw [huniv]; trivial
  have heq := (mem_latticeClosure_insert_iff_of_isCoatom hm_star hc hmc d).mp hc_cl
  exact le_sup_right.trans_eq heq

private theorem maximal_dual_of_minimal {L : Type*} [Lattice L] [BoundedOrder L]
    {S : Sublattice L} {m : L} (hm : Minimal (fun x ↦ x ∈ S ∧ x ≠ ⊥) m) :
    Maximal (fun x : Lᵒᵈ ↦ x ∈ dualSublattice S ∧ x ≠ ⊤) (OrderDual.toDual m) := by
  refine ⟨⟨(mem_dualSublattice_iff S _).mpr hm.prop.1,
    fun h ↦ hm.prop.2 (OrderDual.toDual.injective h)⟩, fun y hy hmy ↦ ?_⟩
  exact hm.le_of_le ⟨(mem_dualSublattice_iff S _).mp hy.1,
    fun h ↦ hy.2 (congrArg OrderDual.toDual h)⟩ hmy

/-- Dual of `gist`: for a sublattice `S`, a minimal element `m_star` of `S \ {⊥}`, an atom
`a < m_star`, and any `d`, we have `a ∈ latticeClosure (insert d S)` iff `m_star ⊓ d = a`. -/
theorem mem_latticeClosure_insert_iff_of_isAtom {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] [Lattice.IsMeetSemidistributive L] {S : Sublattice L} {m_star a : L}
    (hm_star : Minimal (fun x ↦ x ∈ S ∧ x ≠ ⊥) m_star) (ha : IsAtom a)
    (hma : a < m_star) (d : L) :
    a ∈ latticeClosure (insert d (S : Set L)) ↔ m_star ⊓ d = a := by
  have hmem : OrderDual.toDual a ∈
      latticeClosure (insert (OrderDual.toDual d) (dualSublattice S : Set Lᵒᵈ)) ↔
      a ∈ latticeClosure (insert d (S : Set L)) := by
    have hpre : OrderDual.ofDual ⁻¹' insert d (S : Set L) =
        insert (OrderDual.toDual d) (dualSublattice S : Set Lᵒᵈ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_insert_iff, SetLike.mem_coe, mem_dualSublattice_iff]
      exact or_congr_left ⟨fun h ↦ h ▸ rfl, fun h ↦ h ▸ rfl⟩
    rw [← hpre, ← ofDual_preimage_latticeClosure]; rfl
  have hgist := mem_latticeClosure_insert_iff_of_isCoatom
    (maximal_dual_of_minimal hm_star) ha.dual hma (OrderDual.toDual d)
  rw [← hmem, hgist]
  exact ⟨fun h ↦ OrderDual.toDual.injective h, fun h ↦ congrArg OrderDual.toDual h⟩

/-- Dual of `isGreatest_complSet_of_isCoatom_of_gt`: when `S` is maximal in an `SD_∧` lattice,
an atom `a < m_star` is the least element of `complSet S`. -/
theorem isLeast_complSet_of_isAtom_of_lt {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice.IsMeetSemidistributive L] {S : Sublattice L} (hS : IsMaximalSublattice S)
    {m_star a : L} (hm_star : Minimal (fun x ↦ x ∈ S ∧ x ≠ ⊥) m_star) (ha : IsAtom a)
    (hma : a < m_star) : IsLeast (complSet S) a := by
  have hgt := isGreatest_complSet_of_isCoatom_of_gt hS.dual (maximal_dual_of_minimal hm_star)
    ha.dual hma
  exact ⟨by rw [complSet_dualSublattice] at hgt; exact hgt.1,
    fun x hx ↦ hgt.2 (by rw [complSet_dualSublattice]; exact hx)⟩

end Gist

/-! ### 4. Greatest or Least Element in the Complement (`greatestelementinC`) -/

section GreatestElementInC

private theorem Iic_subset_of_isGreatest_complSet {L : Type*} [Lattice L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) {a b : L} (ha : IsGreatest (complSet M) a) (hba : b < a)
    (hle : ∀ m ∈ M, m < a → m ≤ b) : Set.Iic b ⊆ (M : Set L) := by
  have hsup_mix : ∀ {u v : L}, u ∈ M → v ≤ b → u ⊔ v ∈ (M : Set L) ∪ Set.Iic b := by
    intro u v huM hvb
    by_cases hua : u ≤ a
    · have hlt : u < a := lt_of_le_of_ne hua fun h ↦ (mem_complSet_iff M a).mp ha.1 (h ▸ huM)
      exact Set.mem_union_right _ (sup_le (hle u huM hlt) hvb)
    · refine Set.mem_union_left _ ?_
      by_contra hnotM
      exact hua (le_sup_left.trans (ha.2 ((mem_complSet_iff M _).mpr hnotM)))
  let S : Sublattice L := Sublattice.ofIsSublattice ((M : Set L) ∪ Set.Iic b) ⟨?_, ?_⟩
  · have hMS : M ≤ S := Set.subset_union_left
    rcases hMS.eq_or_lt with heq | hlt
    · intro x hx; rw [heq]; exact Set.mem_union_right _ hx
    · have haS : a ∈ (S : Set L) := by rw [hM.eq_top_of_lt hlt]; exact Sublattice.mem_top a
      rcases haS with haM | hab
      · exact False.elim ((mem_complSet_iff M a).mp ha.1 haM)
      · exact False.elim (hba.not_ge hab)
  · rintro x hx y hy
    rcases hx with hxM | hxb <;> rcases hy with hyM | hyb
    · exact Set.mem_union_left _ (M.sup_mem hxM hyM)
    · exact hsup_mix hxM hyb
    · rw [sup_comm x y]; exact hsup_mix hyM hxb
    · exact Set.mem_union_right _ (sup_le hxb hyb)
  · rintro x hx y hy
    rcases hx with hxM | hxb <;> rcases hy with hyM | hyb
    · exact Set.mem_union_left _ (M.inf_mem hxM hyM)
    · exact Set.mem_union_right _ (inf_le_right.trans hyb)
    · exact Set.mem_union_right _ (inf_le_left.trans hxb)
    · exact Set.mem_union_right _ (inf_le_left.trans hxb)

private theorem mUnder_mem_lt_of_exists {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {M : Sublattice L} {a : L} (ha : a ∈ complSet M) (hex : ∃ m ∈ M, m < a) :
    mUnder M a ∈ M ∧ mUnder M a < a := by
  let _ : Fintype L := Fintype.ofFinite L
  let _ := Classical.decPred fun m : L ↦ m ∈ M ∧ m < a
  let T : Finset L := Finset.univ.filter fun m : L ↦ m ∈ M ∧ m < a
  obtain ⟨m₀, hm₀M, hm₀a⟩ := hex
  have hT : T.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀M, hm₀a⟩⟩
  have hm_mem : mUnder M a ∈ M := by
    rw [mUnder_def, ← Finset.sup'_eq_sup hT]
    exact M.supClosed.finsetSup'_mem hT fun m hm ↦ (Finset.mem_filter.mp hm).2.1
  have hm_lt : mUnder M a < a := lt_of_le_of_ne (mUnder_le_iff.mpr fun _ _ hm ↦ hm.le)
    fun heq ↦ (mem_complSet_iff M a).mp ha (heq ▸ hm_mem)
  exact ⟨hm_mem, hm_lt⟩

private theorem mUnder_covBy_of_isGreatest {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {M : Sublattice L} (hM : IsMaximalSublattice M) {a : L} (ha : IsGreatest (complSet M) a)
    (hm_lt : mUnder M a < a) : mUnder M a ⋖ a := by
  by_contra hncov
  obtain ⟨b, hmb, hba⟩ := (not_covBy_iff hm_lt).mp hncov
  have hb_sub : Set.Iic b ⊆ (M : Set L) :=
    Iic_subset_of_isGreatest_complSet hM ha hba fun m hm hma ↦ (le_mUnder hm hma).trans hmb.le
  exact hmb.not_ge (le_mUnder (hb_sub le_rfl) hba)

/-- Theorem `greatestelementinC` (meet-closure): if `M` is a maximal sublattice of a finite
`SD_∨` lattice and `complSet M` has a greatest element `a`, then `complSet M` is closed under
meet (`InfClosed`). -/
theorem infClosed_complSet_of_isGreatest {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice.IsJoinSemidistributive L] {M : Sublattice L} (hM : IsMaximalSublattice M) {a : L}
    (ha : IsGreatest (complSet M) a) : InfClosed (complSet M) := by
  by_cases hex : ∃ m ∈ M, m < a
  · obtain ⟨-, hm_lt⟩ := mUnder_mem_lt_of_exists ha.1 hex
    have hm_cov := mUnder_covBy_of_isGreatest hM ha hm_lt
    have hm_sub : Set.Iic (mUnder M a) ⊆ (M : Set L) :=
      Iic_subset_of_isGreatest_complSet hM ha hm_lt fun _ hm hma ↦ le_mUnder hm hma
    intro b hb c hc
    by_contra hbc
    have hbcM : b ⊓ c ∈ M := by
      by_contra hnotM; exact hbc ((mem_complSet_iff M _).mpr hnotM)
    have hbc_lt : b ⊓ c < a := lt_of_le_of_ne (inf_le_left.trans (ha.2 hb)) fun h ↦
      (mem_complSet_iff M a).mp ha.1 (h ▸ hbcM)
    have hbc_le : b ⊓ c ≤ mUnder M a := le_mUnder hbcM hbc_lt
    have hsup_eq : ∀ x ∈ complSet M, mUnder M a ⊔ x = a := fun x hx ↦ by
      have hnx : ¬ x ≤ mUnder M a := fun hle ↦ (mem_complSet_iff M x).mp hx (hm_sub hle)
      have hlt : mUnder M a < mUnder M a ⊔ x := lt_of_le_of_ne le_sup_left fun h ↦
        hnx (le_sup_right.trans_eq h.symm)
      exact (sup_le hm_lt.le (ha.2 hx)).eq_or_lt.resolve_right (hm_cov.2 hlt)
    have hsd := Lattice.IsJoinSemidistributive.sup_inf_eq (hsup_eq b hb) (hsup_eq c hc)
    rw [sup_eq_left.mpr hbc_le] at hsd
    exact hm_lt.ne hsd
  · intro b hb c hc
    refine (mem_complSet_iff M _).mpr fun hbcM ↦ hex ⟨b ⊓ c, hbcM, ?_⟩
    exact lt_of_le_of_ne (inf_le_left.trans (ha.2 hb)) fun h ↦
      (mem_complSet_iff M a).mp ha.1 (h ▸ hbcM)

/-- Theorem `greatestelementinC`: if `M` is a maximal sublattice of a finite `SD_∨` lattice and
`complSet M` has a greatest element `a`, then `complSet M` is an interval. -/
theorem isInterval_complSet_of_isGreatest {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice.IsJoinSemidistributive L] {M : Sublattice L} (hM : IsMaximalSublattice M) {a : L}
    (ha : IsGreatest (complSet M) a) : IsInterval (complSet M) := by
  by_cases hex : ∃ m ∈ M, m < a
  · classical
    obtain ⟨-, hm_lt⟩ := mUnder_mem_lt_of_exists ha.1 hex
    have hm_sub : Set.Iic (mUnder M a) ⊆ (M : Set L) :=
      Iic_subset_of_isGreatest_complSet hM ha hm_lt fun _ hm hma ↦ le_mUnder hm hma
    have hinf := infClosed_complSet_of_isGreatest hM ha
    let Cfin : Finset L := (Set.toFinite (complSet M)).toFinset
    have hCfin : Cfin.Nonempty := ⟨a, (Set.Finite.mem_toFinset _).mpr ha.1⟩
    let d : L := Cfin.inf' hCfin id
    have hdC : d ∈ complSet M := hinf.finsetInf'_mem hCfin fun x hx ↦
      (Set.Finite.mem_toFinset _).mp hx
    have hda : d ≤ a := Finset.inf'_le id ((Set.Finite.mem_toFinset _).mpr ha.1)
    refine (isInterval_iff (complSet M)).mpr
      ⟨d, a, hda, Set.Subset.antisymm (fun x hx ↦ ⟨?_, ha.2 hx⟩) fun f ⟨hdf, hfa⟩ ↦ ?_⟩
    · exact Finset.inf'_le id ((Set.Finite.mem_toFinset _).mpr hx)
    · refine (mem_complSet_iff M f).mpr fun hfM ↦ ?_
      have hlt : f < a := lt_of_le_of_ne hfa fun h ↦ (mem_complSet_iff M a).mp ha.1 (h ▸ hfM)
      exact (mem_complSet_iff M d).mp hdC (hm_sub (hdf.trans (le_mUnder hfM hlt)))
  · refine (isInterval_iff (complSet M)).mpr ⟨⊥, a, bot_le, Set.Subset.antisymm
      (fun x hx ↦ ⟨bot_le, ha.2 hx⟩)
      fun x ⟨_, hxa⟩ ↦ (mem_complSet_iff M x).mpr fun hxM ↦ hex ⟨x, hxM, ?_⟩⟩
    exact lt_of_le_of_ne hxa fun h ↦ (mem_complSet_iff M a).mp ha.1 (h ▸ hxM)

private theorem isGreatest_dual_of_isLeast {L : Type*} [Lattice L] {M : Sublattice L} {a : L}
    (ha : IsLeast (complSet M) a) :
    IsGreatest (complSet (dualSublattice M)) (OrderDual.toDual a) :=
  ⟨by rw [complSet_dualSublattice]; exact ha.1,
   fun _ hx ↦ ha.2 (by rw [complSet_dualSublattice] at hx; exact hx)⟩

/-- Dual of `infClosed_complSet_of_isGreatest`: in a finite `SD_∧` lattice, if `complSet M` has
a least element `a`, then `complSet M` is closed under join (`SupClosed`). -/
theorem supClosed_complSet_of_isLeast {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice.IsMeetSemidistributive L] {M : Sublattice L} (hM : IsMaximalSublattice M) {a : L}
    (ha : IsLeast (complSet M) a) : SupClosed (complSet M) := by
  have hinf := infClosed_complSet_of_isGreatest hM.dual (isGreatest_dual_of_isLeast ha)
  intro x hx y hy
  have hres := hinf (a := OrderDual.toDual x) (by rw [complSet_dualSublattice]; exact hx)
    (b := OrderDual.toDual y) (by rw [complSet_dualSublattice]; exact hy)
  rw [complSet_dualSublattice] at hres
  exact hres

/-- Dual of `greatestelementinC`: in a finite `SD_∧` lattice, if `complSet M` has a least element
`a`, then `complSet M` is an interval. -/
theorem isInterval_complSet_of_isLeast {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice.IsMeetSemidistributive L] {M : Sublattice L} (hM : IsMaximalSublattice M) {a : L}
    (ha : IsLeast (complSet M) a) : IsInterval (complSet M) := by
  have hint := isInterval_complSet_of_isGreatest hM.dual (isGreatest_dual_of_isLeast ha)
  rw [complSet_dualSublattice] at hint
  exact (isInterval_iff_toDual (complSet M)).mp hint

end GreatestElementInC

/-! ### 5. Coatoms and Atoms in the Complement (`coat`) -/

section CoatomsAndAtoms

/-- Corollary `coat` (first part): in a finite `SD_∨` lattice, if a coatom `a` lies in the
complement of a maximal sublattice `M`, then `a` is the greatest element of `complSet M`. -/
theorem isGreatest_complSet_of_isCoatom {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice.IsJoinSemidistributive L] {M : Sublattice L} (hM : IsMaximalSublattice M) {a : L}
    (ha : IsCoatom a) (haC : a ∈ complSet M) : IsGreatest (complSet M) a := by
  refine ⟨haC, fun d hd ↦ ?_⟩
  by_contra hnda
  have huniv := (isMaximalSublattice_iff_latticeClosure_eq_univ M).mp hM |>.2 d
    ((mem_complSet_iff M d).mp hd)
  have ha_cl : a ∈ latticeClosure (insert d (M : Set L)) := by rw [huniv]; trivial
  refine not_mem_latticeClosure_of_not_mem_supClosure_of_isCoatom ha ?_ ha_cl
  rintro ⟨t, ht, hts, hta⟩
  by_cases hdt : d ∈ t
  · exact hnda (hta ▸ Finset.le_sup' id hdt)
  · have htM : ∀ x ∈ t, x ∈ M := fun x hx ↦ by
      rcases hts hx with rfl | hxM
      · exact False.elim (hdt hx)
      · exact hxM
    exact (mem_complSet_iff M a).mp haC (hta ▸ M.supClosed.finsetSup'_mem ht htM)

/-- Corollary `coat`: in a finite `SD_∨` lattice, if the complement of a maximal sublattice `M`
contains a coatom `a`, then `complSet M` is an interval. -/
theorem isInterval_complSet_of_isCoatom {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice.IsJoinSemidistributive L] {M : Sublattice L} (hM : IsMaximalSublattice M) {a : L}
    (ha : IsCoatom a) (haC : a ∈ complSet M) : IsInterval (complSet M) :=
  isInterval_complSet_of_isGreatest hM (isGreatest_complSet_of_isCoatom hM ha haC)

/-- Dual of `isGreatest_complSet_of_isCoatom`: in a finite `SD_∧` lattice, if an atom `a` lies
in the complement of a maximal sublattice `M`, then `a` is the least element of `complSet M`. -/
theorem isLeast_complSet_of_isAtom {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice.IsMeetSemidistributive L] {M : Sublattice L} (hM : IsMaximalSublattice M) {a : L}
    (ha : IsAtom a) (haC : a ∈ complSet M) : IsLeast (complSet M) a := by
  have hgt := isGreatest_complSet_of_isCoatom hM.dual ha.dual
    (by rw [complSet_dualSublattice]; exact haC)
  exact ⟨haC, fun x hx ↦ hgt.2 (by rw [complSet_dualSublattice]; exact hx)⟩

/-- Dual of `coat`: in a finite `SD_∧` lattice, if the complement of a maximal sublattice `M`
contains an atom `a`, then `complSet M` is an interval. -/
theorem isInterval_complSet_of_isAtom {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    [Lattice.IsMeetSemidistributive L] {M : Sublattice L} (hM : IsMaximalSublattice M) {a : L}
    (ha : IsAtom a) (haC : a ∈ complSet M) : IsInterval (complSet M) :=
  isInterval_complSet_of_isLeast hM (isLeast_complSet_of_isAtom hM ha haC)

end CoatomsAndAtoms

end Papers.arxiv_2507_22682
