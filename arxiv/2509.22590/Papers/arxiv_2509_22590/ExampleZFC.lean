module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Hayden Pecoraro, "New examples in
   the study of selectively separable spaces", arXiv:2509.22590,
   https://arxiv.org/abs/2509.22590. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22590.StageConstruction

/-!
# ZFC Example of a Countable $mH$-Separable Space That Is Not $H$-Separable

Formalization in Lean with standard axioms of Theorem 1 and Theorem `\label{justwH}` of Dow
and Pecoraro (`arXiv:2509.22590`): there exists a countable, Hausdorff, zero-dimensional
$mH$-separable ($wH$-separable) topological space that is not $H$-separable, witnessed by
$(\mathbb{Q}, \tau_{\mathfrak{b}})$ from `StageConstruction`.

## Main declarations

- `Papers.arxiv_2509_22590.isMHSeparableSpace_tau_b`:
  $(\mathbb{Q}, \tau_{\mathfrak{b}})$ is $mH$-separable.
- `Papers.arxiv_2509_22590.exists_countable_t2_zeroDim_isMHSeparable_not_isHSeparable`:
  existence of a countable Hausdorff zero-dimensional $mH$-separable space that is not
  $H$-separable.
- `Papers.arxiv_2509_22590.exists_countable_t2_zeroDim_isWHSeparable_not_isHSeparable`:
  Theorem 1 (`Hseparable.tex:87-89`), the corresponding $wH$-separable witness.
- `Papers.arxiv_2509_22590.exists_countable_isMHSeparable_not_isHSeparable`:
  Theorem `\label{justwH}` (`Hseparable.tex:634-637`).

## Source correspondence

`Hseparable.tex`: Theorem 1 (lines 87–89), localization reduction
(lines 170–175), and Theorem `\label{justwH}` with its Case 1 / Case 2 proof (lines 634–890).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_22590

public section

open Filter Topology Cardinal
open scoped Cardinal Function Topology

/-! ### Localization reduction and properties of the annulus-stratified dense set $D$ -/

private lemma isMHSeparableSpace_tau_b_of_local
    (hlocal : ∀ D_seq : ℕ → Set ℚ, Antitone D_seq →
      (∀ n : ℕ, @Dense ℚ (basisTopology tau_b) (D_seq n)) →
      ∀ q : ℚ, ∃ H : ℕ → Set ℚ,
        (∀ n : ℕ, H n ⊆ D_seq n ∧ (H n).Finite) ∧
        (∀ W ∈ tau_b, q ∈ W → ∀ᶠ n in atTop, (W ∩ H n).Nonempty)) :
    @Topology.IsMHSeparableSpace ℚ (basisTopology tau_b) := by
  classical
  let _ : TopologicalSpace ℚ := basisTopology tau_b
  rw [Topology.isMHSeparableSpace_iff]
  intro D_seq hD_anti hD_dense
  choose H hH_sub hH_hit using hlocal D_seq hD_anti hD_dense
  let F : ℕ → Set ℚ := fun n ↦ ⋃ i ∈ Finset.range (n + 1), H (enumRat i) n
  refine ⟨F, fun n ↦ ⟨?_, ?_⟩, fun A hA ↦ ?_⟩
  · intro x hx
    obtain ⟨i, _, hxi⟩ := Set.mem_iUnion₂.mp hx
    exact (hH_sub (enumRat i) n).1 hxi
  · exact (Finset.finite_toSet (Finset.range (n + 1))).biUnion
      fun i _ ↦ (hH_sub (enumRat i) n).2
  · rw [dense_iff_inter_open]
    intro O hO ⟨q, hqO⟩
    obtain ⟨W, hW, hqW, hWO⟩ :=
      isClopenBasis_tau_b.isTopologicalBasis.exists_subset_of_mem_open hqO hO
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hH_hit q W hW hqW)
    obtain ⟨n, hnA, hn_gt⟩ := hA.exists_gt (max N (enumRat.symm q))
    have hNn : N ≤ n := (le_max_left N (enumRat.symm q)).trans hn_gt.le
    have hqn : enumRat.symm q < n + 1 :=
      Nat.lt_succ_of_le ((le_max_right N (enumRat.symm q)).trans hn_gt.le)
    obtain ⟨y, hyW, hyH⟩ := hN n hNn
    refine ⟨y, hWO hyW, Set.mem_iUnion₂.mpr ⟨n, hnA, Set.mem_iUnion₂.mpr
      ⟨enumRat.symm q, Finset.mem_coe.mpr (Finset.mem_range.mpr hqn), ?_⟩⟩⟩
    rwa [enumRat.apply_symm_apply]

private lemma exists_annulus_of_ne {q y : ℚ} (hy0 : y ∈ basicNbhd q 0) (hyq : y ≠ q) :
    ∃ r : ℕ, y ∈ annulus q r := by
  classical
  have hex_not : ∃ r : ℕ, y ∉ basicNbhd q (r + 1) := by
    by_contra! hall
    apply hyq
    have hall' : ∀ n : ℕ, y ∈ basicNbhd q n := fun n ↦ match n with
      | 0 => hy0
      | k + 1 => hall k
    exact Set.mem_singleton_iff.mp (iInter_basicNbhd q ▸ Set.mem_iInter.mpr hall')
  let r := Nat.find hex_not
  refine ⟨r, mem_annulus_iff.mpr ⟨?_, Nat.find_spec hex_not⟩⟩
  cases hr : r with
  | zero => exact hy0
  | succ k =>
    by_contra hnot
    exact Nat.find_min hex_not (show k < r by omega) hnot

private lemma isOpen_annulus_tau_b (q : ℚ) (r : ℕ) :
    @IsOpen ℚ (basisTopology tau_b) (annulus q r) := by
  have hann_eq : annulus q r = basicNbhd q r \ basicNbhd q (r + 1) := by
    ext x; simp [mem_annulus_iff]
  rw [hann_eq]
  refine TopologicalSpace.generateFrom_anti tau0_sub_tau_b _ ?_
  let _ : TopologicalSpace ℚ := basisTopology tau0
  exact (isClopenBasis_tau0.isOpen (basicNbhd_mem_tau0 q r)).sdiff
    (isClopenBasis_tau0.isClopen (basicNbhd_mem_tau0 q (r + 1))).1

private lemma annulus_stratified_props {D_seq : ℕ → Set ℚ}
    (hD_dense : ∀ n : ℕ, @Dense ℚ (basisTopology tau_b) (D_seq n)) (q : ℚ) :
    let D : Set ℚ := ⋃ n : ℕ, D_seq n ∩ annulus q n
    q ∉ D ∧
    (∀ {m : ℕ} {x : ℚ}, x ∈ D → x ∈ basicNbhd q m →
      ∃ r : ℕ, m ≤ r ∧ x ∈ D_seq r ∩ annulus q r) ∧
    (∀ W ∈ tau_b, q ∈ W → (W ∩ D).Nonempty) := by
  intro D
  refine ⟨?_, ?_, ?_⟩
  · rintro hqD
    obtain ⟨n, _, hq_ann⟩ := Set.mem_iUnion.mp hqD
    exact (mem_annulus_iff.mp hq_ann).2 (mem_basicNbhd_self q (n + 1))
  · intro m x hxD hxm
    obtain ⟨r, hxDr, hx_ann⟩ := Set.mem_iUnion.mp hxD
    have hmr : m ≤ r := by
      by_contra! hrm
      exact (mem_annulus_iff.mp hx_ann).2 (basicNbhd_anti q (Nat.succ_le_of_lt hrm) hxm)
    exact ⟨r, hmr, hxDr, hx_ann⟩
  · intro W hW hqW
    let _ : TopologicalSpace ℚ := basisTopology tau_b
    let t : List Bool := if phiMap q = [] then [true] else []
    have ht_ne : t ≠ phiMap q := by
      dsimp [t]
      split_ifs with h
      · rw [h]; decide
      · exact Ne.symm h
    have hW0_open : IsOpen (W ∩ basicNbhd q 0) :=
      (isClopenBasis_tau_b.isOpen hW).inter
        (isClopenBasis_tau_b.isOpen (tau0_sub_tau_b (basicNbhd_mem_tau0 q 0)))
    obtain ⟨y, ⟨hyW, hy0⟩, hyQ⟩ :=
      (dense_Q_part_tau_b t).inter_open_nonempty (W ∩ basicNbhd q 0)
        hW0_open ⟨q, hqW, mem_basicNbhd_self q 0⟩
    have hyq : y ≠ q := fun heq ↦ ht_ne ((mem_Q_part_iff_phiMap_eq.mp hyQ).symm.trans
      (heq ▸ rfl))
    obtain ⟨r, hy_ann⟩ := exists_annulus_of_ne hy0 hyq
    have hopen : IsOpen (W ∩ annulus q r) :=
      (isClopenBasis_tau_b.isOpen hW).inter (isOpen_annulus_tau_b q r)
    obtain ⟨z, ⟨hzW, hz_ann⟩, hzDr⟩ :=
      (hD_dense r).inter_open_nonempty (W ∩ annulus q r) hopen ⟨y, hyW, hy_ann⟩
    exact ⟨z, hzW, Set.mem_iUnion.mpr ⟨r, hzDr, hz_ann⟩⟩

private lemma closure_inter_D_mem {D_seq : ℕ → Set ℚ}
    (hD_dense : ∀ n : ℕ, @Dense ℚ (basisTopology tau_b) (D_seq n)) {q : ℚ}
    {U : Set ℚ} (hU : U ∈ tau_b) (hqU : q ∈ U) (m : ℕ) :
    q ∈ @closure ℚ (basisTopology tau_b) (U ∩ basicNbhd q m ∩ ⋃ n : ℕ, D_seq n ∩ annulus q n) := by
  let _ : TopologicalSpace ℚ := basisTopology tau_b
  rw [mem_closure_iff]
  intro O hO hqO
  have hOU_open : IsOpen (O ∩ (U ∩ basicNbhd q m)) :=
    hO.inter ((isClopenBasis_tau_b.isOpen hU).inter
      (isClopenBasis_tau_b.isOpen (tau0_sub_tau_b (basicNbhd_mem_tau0 q m))))
  have hqOU : q ∈ O ∩ (U ∩ basicNbhd q m) := ⟨hqO, hqU, mem_basicNbhd_self q m⟩
  obtain ⟨W, hW, hqW, hW_sub⟩ :=
    isClopenBasis_tau_b.isTopologicalBasis.exists_subset_of_mem_open hqOU hOU_open
  obtain ⟨z, hzW, hzD⟩ := (annulus_stratified_props hD_dense q).2.2 W hW hqW
  have hz := hW_sub hzW
  exact ⟨z, hz.1, ⟨hz.2.1, hz.2.2⟩, hzD⟩

/-! ### Tree antichain bounding lemma -/

private def lcp : List Bool → List Bool → List Bool
  | x :: xs, y :: ys => if x = y then x :: lcp xs ys else []
  | _, _ => []

private lemma lcp_prefix_left (a b : List Bool) : lcp a b <+: a := by
  induction a generalizing b with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases b with
    | nil => simp [lcp]
    | cons y ys =>
      dsimp [lcp]
      split_ifs with hxy
      · subst hxy; exact List.cons_prefix_cons.mpr ⟨rfl, ih ys⟩
      · exact List.nil_prefix

private lemma lcp_prefix_right (a b : List Bool) : lcp a b <+: b := by
  induction a generalizing b with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases b with
    | nil => simp [lcp]
    | cons y ys =>
      dsimp [lcp]
      split_ifs with hxy
      · subst hxy; exact List.cons_prefix_cons.mpr ⟨rfl, ih ys⟩
      · exact List.nil_prefix

private lemma lcp_split_of_incomp {a b : List Bool} (hab : ¬ a <+: b) (hba : ¬ b <+: a) :
    ((lcp a b ++ [true] <+: a ∧ lcp a b ++ [false] <+: b) ∨
      (lcp a b ++ [false] <+: a ∧ lcp a b ++ [true] <+: b)) ∧
    (lcp a b).length < b.length := by
  induction a generalizing b with
  | nil => exact (hab (List.nil_prefix)).elim
  | cons x xs ih =>
    cases b with
    | nil => exact (hba (List.nil_prefix)).elim
    | cons y ys =>
      dsimp [lcp]
      split_ifs with hxy
      · subst hxy
        have h1 : ¬ xs <+: ys := fun h ↦ hab (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        have h2 : ¬ ys <+: xs := fun h ↦ hba (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        obtain ⟨hor, hlen⟩ := ih h1 h2
        refine ⟨hor.imp ?_ ?_, by simp [hlen]⟩ <;>
          · rintro ⟨ha, hb⟩
            exact ⟨List.cons_prefix_cons.mpr ⟨rfl, ha⟩, List.cons_prefix_cons.mpr ⟨rfl, hb⟩⟩
      · refine ⟨?_, by simp⟩
        cases x <;> cases y
        · exact (hxy rfl).elim
        · exact Or.inr ⟨List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩,
            List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩⟩
        · exact Or.inl ⟨List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩,
            List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩⟩
        · exact (hxy rfl).elim

private lemma eq_branchPrefix_of_prefix {s : List Bool} {ρ : ℕ → Bool} {m : ℕ}
    (hs : s <+: branchPrefix ρ m) : s = branchPrefix ρ s.length := by
  apply List.ext_getElem (by rw [branchPrefix_length])
  intro i hi1 hi2
  rw [branchPrefix_getElem]
  have hget := List.IsPrefix.getElem hs hi1
  rwa [branchPrefix_getElem] at hget

private lemma prefix_or_split {t p : List Bool} :
    t <+: p ∨ (p ++ [true] <+: t) ∨ (p ++ [false] <+: t) ∨ (¬ t <+: p ∧ ¬ p <+: t) := by
  by_cases h1 : t <+: p
  · exact Or.inl h1
  · by_cases h2 : p <+: t
    · obtain ⟨rest, rfl⟩ := h2
      cases rest with
      | nil => exact Or.inl (by simp)
      | cons b bs =>
        cases b
        · exact Or.inr (Or.inr (Or.inl ⟨bs, by simp⟩))
        · exact Or.inr (Or.inl ⟨bs, by simp⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

private lemma exists_finset_branch_cover_of_no_antichain :
    ∀ (w : ℕ) (T : Set (List Bool)),
      (¬ ∃ F : Finset (List Bool),
        (F : Set (List Bool)) ⊆ T ∧ IsPrefixAntiChain (F : Set (List Bool)) ∧ F.card = w + 1) →
      ∃ F : Finset (ℕ → Bool), F.card ≤ w ∧ T ⊆ ⋃ ρ ∈ F, Set.range (branchPrefix ρ) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro T hno
    classical
    rcases Set.eq_empty_or_nonempty T with rfl | hT_ne
    · exact ⟨∅, Nat.zero_le w, by simp⟩
    have hw_pos : 1 ≤ w := by
      by_contra! hw0
      obtain rfl : w = 0 := Nat.lt_one_iff.mp hw0
      obtain ⟨t, ht⟩ := hT_ne
      refine hno ⟨{t}, by simpa using ht, ?_, Finset.card_singleton t⟩
      rw [isPrefixAntiChain_iff]
      intro s₁ hs₁ s₂ hs₂ hne
      rw [Finset.mem_coe, Finset.mem_singleton] at hs₁ hs₂
      exact (hne (hs₁.trans hs₂.symm)).elim
    by_cases hchain : IsPrefixChain T
    · have hex_ρ : ∃ ρ : ℕ → Bool, T ⊆ Set.range (branchPrefix ρ) := by
        by_cases hT_fin : T.Finite
        · obtain ⟨t_max, ht_max, hmax⟩ := hT_fin.toFinset.exists_max_image List.length
            (let ⟨t, ht⟩ := hT_ne; ⟨t, hT_fin.mem_toFinset.mpr ht⟩)
          let ρ : ℕ → Bool := fun n ↦ if h : n < t_max.length then t_max[n]'h else false
          refine ⟨ρ, fun t htT ↦ ⟨t.length, ?_⟩⟩
          have hle : t.length ≤ t_max.length := hmax t (hT_fin.mem_toFinset.mpr htT)
          have ht_pref : t <+: t_max := by
            rcases (isPrefixChain_iff.mp hchain) t htT t_max
                (hT_fin.mem_toFinset.mp ht_max) with h1 | h2
            · exact h1
            · have heq_len : t_max.length = t.length := le_antisymm h2.length_le hle
              obtain rfl := h2.eq_of_length heq_len
              exact List.prefix_rfl
          apply List.ext_getElem (by rw [branchPrefix_length])
          intro i hi1 hi2
          rw [branchPrefix_length] at hi1
          rw [branchPrefix_getElem]
          dsimp only [ρ]
          have hi_max : i < t_max.length := lt_of_lt_of_le hi1 hle
          rw [dite_eq_left hi_max]
          exact (List.IsPrefix.getElem ht_pref hi1).symm
        · have hT_inf : T.Infinite := hT_fin
          have hex_long : ∀ n : ℕ, ∃ t ∈ T, n < t.length := by
            intro n
            have hfin_le : {t ∈ T | t.length ≤ n}.Finite := by
              let enc : {t ∈ T | t.length ≤ n} → Fin (n + 1) × (Fin (n + 1) → Bool) := fun t ↦
                (⟨t.1.length, Nat.lt_succ_of_le t.2.2⟩, fun i ↦ t.1.getD i.1 false)
              refine Finite.of_injective enc fun a b h ↦ Subtype.ext ?_
              have hlen : a.1.length = b.1.length := Fin.mk.inj (Prod.mk.inj h).1
              have hfun := (Prod.mk.inj h).2
              refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
              have h1 := congr_fun hfun ⟨i, Nat.lt_succ_of_lt (hi1.trans_le a.2.2)⟩
              simpa [enc, hi1, hi2] using h1
            obtain ⟨t, htT, hnot⟩ := (hT_inf.sdiff hfin_le).nonempty
            exact ⟨t, htT, Nat.not_le.mp fun hle ↦ hnot ⟨htT, hle⟩⟩
          choose tLong htLong_mem htLong_len using hex_long
          let ρ : ℕ → Bool := fun n ↦ (tLong n)[n]'(htLong_len n)
          refine ⟨ρ, fun s hsT ↦ ⟨s.length, ?_⟩⟩
          apply List.ext_getElem (by rw [branchPrefix_length])
          intro i hi1 hi2
          rw [branchPrefix_length] at hi1
          rw [branchPrefix_getElem]
          dsimp only [ρ]
          rcases (isPrefixChain_iff.mp hchain) s hsT (tLong i) (htLong_mem i) with hp1 | hp2
          · exact (List.IsPrefix.getElem hp1 hi1).symm
          · exact List.IsPrefix.getElem hp2 (htLong_len i)
      obtain ⟨ρ, hcov⟩ := hex_ρ
      refine ⟨{ρ}, by simpa using hw_pos, fun t ht ↦ ?_⟩
      exact Set.mem_iUnion₂.mpr ⟨ρ, Finset.mem_singleton_self ρ, hcov ht⟩
    · let S_split : Set (List Bool) :=
        {s : List Bool | {t ∈ T | (s ++ [true]) <+: t}.Nonempty ∧
          {t ∈ T | (s ++ [false]) <+: t}.Nonempty}
      have hS_ne : S_split.Nonempty := by
        simp only [isPrefixChain_iff, not_forall, not_or] at hchain
        obtain ⟨a, haT, b, hbT, hab, hba⟩ := hchain
        obtain ⟨hor, _⟩ := lcp_split_of_incomp hab hba
        rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨lcp a b, ⟨a, haT, ha⟩, ⟨b, hbT, hb⟩⟩
        · exact ⟨lcp a b, ⟨b, hbT, hb⟩, ⟨a, haT, ha⟩⟩
      let L_set : Set ℕ := List.length '' S_split
      have hL_ne : L_set.Nonempty := hS_ne.image List.length
      obtain ⟨p, hpS, hp_len⟩ := Nat.sInf_mem hL_ne
      have hp_min : ∀ s ∈ S_split, p.length ≤ s.length := fun s hs ↦
        hp_len ▸ Nat.sInf_le ⟨s, hs, rfl⟩
      let T₁ : Set (List Bool) := {t ∈ T | (p ++ [true]) <+: t}
      let T₂ : Set (List Bool) := {t ∈ T | (p ++ [false]) <+: t}
      have hT₁_ne : T₁.Nonempty := hpS.1
      have hT₂_ne : T₂.Nonempty := hpS.2
      have hincomp : ∀ t₁ ∈ T₁, ∀ t₂ ∈ T₂, ¬ t₁ <+: t₂ ∧ ¬ t₂ <+: t₁ := by
        intro t₁ ⟨_, ht₁⟩ t₂ ⟨_, ht₂⟩
        have hlen₁ : p.length < t₁.length := by
          have := ht₁.length_le; simp at this; omega
        have hlen₂ : p.length < t₂.length := by
          have := ht₂.length_le; simp at this; omega
        have hg₁ : t₁[p.length]'hlen₁ = true := by
          have := List.IsPrefix.getElem ht₁ (i := p.length) (by simp)
          simpa using this.symm
        have hg₂ : t₂[p.length]'hlen₂ = false := by
          have := List.IsPrefix.getElem ht₂ (i := p.length) (by simp)
          simpa using this.symm
        refine ⟨fun h12 ↦ ?_, fun h21 ↦ ?_⟩
        · have := List.IsPrefix.getElem h12 hlen₁
          rw [hg₁, hg₂] at this; exact Bool.noConfusion this
        · have := List.IsPrefix.getElem h21 hlen₂
          rw [hg₁, hg₂] at this; exact Bool.noConfusion this
      have hno_sub : ∀ {T' : Set (List Bool)}, T' ⊆ T →
          ∀ (F : Finset (List Bool)), (F : Set (List Bool)) ⊆ T' →
            IsPrefixAntiChain (F : Set (List Bool)) → F.card ≤ w := by
        intro T' hT' F hFT' hF_ach
        by_contra! hw_lt
        obtain ⟨F', hF'_sub, hF'_card⟩ := Finset.exists_subset_card_eq hw_lt
        refine hno ⟨F', fun x hx ↦ hT' (hFT' (hF'_sub hx)), ?_, hF'_card⟩
        rw [isPrefixAntiChain_iff]
        intro s₁ hs₁ s₂ hs₂ hne
        exact isPrefixAntiChain_iff.mp hF_ach s₁ (hF'_sub hs₁) s₂ (hF'_sub hs₂) hne
      have hT₁_sub : T₁ ⊆ T := fun _ h ↦ h.1
      have hT₂_sub : T₂ ⊆ T := fun _ h ↦ h.1
      let P₁ (m : ℕ) : Prop := ¬ ∃ F : Finset (List Bool),
        (F : Set (List Bool)) ⊆ T₁ ∧ IsPrefixAntiChain (F : Set (List Bool)) ∧ F.card = m + 1
      let P₂ (m : ℕ) : Prop := ¬ ∃ F : Finset (List Bool),
        (F : Set (List Bool)) ⊆ T₂ ∧ IsPrefixAntiChain (F : Set (List Bool)) ∧ F.card = m + 1
      have hP₁_w : P₁ w := by
        rintro ⟨F, hFT₁, hF_ach, hF_card⟩
        have := hno_sub hT₁_sub F hFT₁ hF_ach
        omega
      have hP₂_w : P₂ w := by
        rintro ⟨F, hFT₂, hF_ach, hF_card⟩
        have := hno_sub hT₂_sub F hFT₂ hF_ach
        omega
      have hP₁_ex : ∃ m : ℕ, P₁ m := ⟨w, hP₁_w⟩
      have hP₂_ex : ∃ m : ℕ, P₂ m := ⟨w, hP₂_w⟩
      let k₁ := Nat.find hP₁_ex
      let k₂ := Nat.find hP₂_ex
      have hk₁_no : P₁ k₁ := Nat.find_spec hP₁_ex
      have hk₂_no : P₂ k₂ := Nat.find_spec hP₂_ex
      have hk₁_pos : 1 ≤ k₁ := by
        by_contra! hk0
        obtain ⟨t₁, ht₁⟩ := hT₁_ne
        have h0 : k₁ = 0 := Nat.lt_one_iff.mp hk0
        refine hk₁_no ⟨{t₁}, by simpa using ht₁, ?_, by simp [h0]⟩
        rw [isPrefixAntiChain_iff]
        intro s₁ hs₁ s₂ hs₂ hne
        rw [Finset.mem_coe, Finset.mem_singleton] at hs₁ hs₂
        exact (hne (hs₁.trans hs₂.symm)).elim
      have hk₂_pos : 1 ≤ k₂ := by
        by_contra! hk0
        obtain ⟨t₂, ht₂⟩ := hT₂_ne
        have h0 : k₂ = 0 := Nat.lt_one_iff.mp hk0
        refine hk₂_no ⟨{t₂}, by simpa using ht₂, ?_, by simp [h0]⟩
        rw [isPrefixAntiChain_iff]
        intro s₁ hs₁ s₂ hs₂ hne
        rw [Finset.mem_coe, Finset.mem_singleton] at hs₁ hs₂
        exact (hne (hs₁.trans hs₂.symm)).elim
      obtain ⟨A₁, hA₁_sub, hA₁_ach, hA₁_card⟩ : ∃ A₁ : Finset (List Bool),
          (A₁ : Set (List Bool)) ⊆ T₁ ∧ IsPrefixAntiChain (A₁ : Set (List Bool)) ∧
            A₁.card = k₁ := by
        have hk1_lt : k₁ - 1 < k₁ := by omega
        have hex := Nat.find_min hP₁_ex hk1_lt
        dsimp only [P₁] at hex
        push Not at hex
        obtain ⟨A₁, hA₁_sub, hA₁_ach, hA₁_card⟩ := hex
        exact ⟨A₁, hA₁_sub, hA₁_ach, by omega⟩
      obtain ⟨A₂, hA₂_sub, hA₂_ach, hA₂_card⟩ : ∃ A₂ : Finset (List Bool),
          (A₂ : Set (List Bool)) ⊆ T₂ ∧ IsPrefixAntiChain (A₂ : Set (List Bool)) ∧
            A₂.card = k₂ := by
        have hk2_lt : k₂ - 1 < k₂ := by omega
        have hex := Nat.find_min hP₂_ex hk2_lt
        dsimp only [P₂] at hex
        push Not at hex
        obtain ⟨A₂, hA₂_sub, hA₂_ach, hA₂_card⟩ := hex
        exact ⟨A₂, hA₂_sub, hA₂_ach, by omega⟩
      have hdisj_A : Disjoint A₁ A₂ := by
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        exact (hincomp t (hA₁_sub ht₁) t (hA₂_sub ht₂)).1 List.prefix_rfl
      have hA_ach : IsPrefixAntiChain ((A₁ ∪ A₂ : Finset (List Bool)) : Set (List Bool)) := by
        rw [isPrefixAntiChain_iff]
        intro s₁ hs₁ s₂ hs₂ hne
        rw [Finset.coe_union, Set.mem_union] at hs₁ hs₂
        rcases hs₁ with hs₁ | hs₁ <;> rcases hs₂ with hs₂ | hs₂
        · exact isPrefixAntiChain_iff.mp hA₁_ach s₁ hs₁ s₂ hs₂ hne
        · exact (hincomp s₁ (hA₁_sub hs₁) s₂ (hA₂_sub hs₂)).1
        · exact (hincomp s₂ (hA₁_sub hs₂) s₁ (hA₂_sub hs₁)).2
        · exact isPrefixAntiChain_iff.mp hA₂_ach s₁ hs₁ s₂ hs₂ hne
      have hk_sum : k₁ + k₂ ≤ w := by
        have hle := hno_sub Set.Subset.rfl (A₁ ∪ A₂) (fun t ht ↦ by
          rcases Finset.mem_union.mp ht with h1 | h2
          · exact (hA₁_sub h1).1
          · exact (hA₂_sub h2).1) hA_ach
        rw [Finset.card_union_of_disjoint hdisj_A, hA₁_card, hA₂_card] at hle
        exact hle
      have hk₁_lt : k₁ < w := by omega
      have hk₂_lt : k₂ < w := by omega
      obtain ⟨F₁, hF₁_card, hF₁_cov⟩ := ih k₁ hk₁_lt T₁ hk₁_no
      obtain ⟨F₂, hF₂_card, hF₂_cov⟩ := ih k₂ hk₂_lt T₂ hk₂_no
      let F₁' := F₁.filter fun ρ ↦ (T₁ ∩ Set.range (branchPrefix ρ)).Nonempty
      have hF₁'_card : F₁'.card ≤ k₁ := (Finset.card_filter_le _ _).trans hF₁_card
      have hF₁'_cov : T₁ ⊆ ⋃ ρ ∈ F₁', Set.range (branchPrefix ρ) := by
        intro t ht
        obtain ⟨ρ, hρF₁, htr⟩ := Set.mem_iUnion₂.mp (hF₁_cov ht)
        exact Set.mem_iUnion₂.mpr ⟨ρ, Finset.mem_filter.mpr ⟨hρF₁, t, ht, htr⟩, htr⟩
      have hF₁'_ne : F₁'.Nonempty := by
        obtain ⟨t₁, ht₁⟩ := hT₁_ne
        obtain ⟨ρ, hρ, _⟩ := Set.mem_iUnion₂.mp (hF₁'_cov ht₁)
        exact ⟨ρ, hρ⟩
      refine ⟨F₁' ∪ F₂, (Finset.card_union_le _ _).trans (by omega), fun t htT ↦ ?_⟩
      rcases prefix_or_split (t := t) (p := p) with htp | h1 | h2 | ⟨hnot1, hnot2⟩
      · obtain ⟨ρ, hρF₁'⟩ := hF₁'_ne
        obtain ⟨t₁, ⟨_, ht₁_pref⟩, m, htm⟩ := (Finset.mem_filter.mp hρF₁').2
        have hp_pref : p <+: branchPrefix ρ m :=
          (List.prefix_append p [true]).trans (htm ▸ ht₁_pref)
        exact Set.mem_iUnion₂.mpr ⟨ρ, Finset.mem_union_left _ hρF₁',
          t.length, (eq_branchPrefix_of_prefix (htp.trans hp_pref)).symm⟩
      · obtain ⟨ρ, hρ, htr⟩ := Set.mem_iUnion₂.mp (hF₁'_cov ⟨htT, h1⟩)
        exact Set.mem_iUnion₂.mpr ⟨ρ, Finset.mem_union_left _ hρ, htr⟩
      · obtain ⟨ρ, hρ, htr⟩ := Set.mem_iUnion₂.mp (hF₂_cov ⟨htT, h2⟩)
        exact Set.mem_iUnion₂.mpr ⟨ρ, Finset.mem_union_right _ hρ, htr⟩
      · exfalso
        obtain ⟨hor, hlen⟩ := lcp_split_of_incomp hnot1 hnot2
        have hlcp_in : lcp t p ∈ S_split := by
          obtain ⟨u₁, hu₁T, hu₁_pref⟩ := hT₁_ne
          have hp_u₁ : p <+: u₁ := (List.prefix_append p [true]).trans hu₁_pref
          rcases hor with ⟨ht_true, hp_false⟩ | ⟨ht_false, hp_true⟩
          · exact ⟨⟨t, htT, ht_true⟩, ⟨u₁, hu₁T, hp_false.trans hp_u₁⟩⟩
          · exact ⟨⟨u₁, hu₁T, hp_true.trans hp_u₁⟩, ⟨t, htT, ht_false⟩⟩
        exact not_lt_of_ge (hp_min _ hlcp_in) hlen

/-! ### Shared limit-stage $\omega$-sequence submodel helper -/

private noncomputable def domIdx (g : ℕ → ℕ) : BIdx :=
  Classical.choose (not_isEventuallyBounded_unboundedFam g)

private lemma domIdx_spec (g : ℕ → ℕ) :
    ∃ᶠ n in atTop, g n < unboundedFam (domIdx g) n :=
  Classical.choose_spec (not_isEventuallyBounded_unboundedFam g)

private noncomputable def gammaDom : ZFSet.{0} :=
  zfRangeSmall fun g : ℕ → ℕ ↦ ZFSet.pair (seqToZF g) (domIdx g).1.toZFSet

private lemma gammaDom_mem_hereditarilyLt :
    gammaDom ∈ ZFSet.hereditarilyLt thetaCard := by
  refine zfRangeSmall_mem_hereditarilyLt ?_ fun g ↦ pair_mem_hereditarilyLt
    (seqToZF_mem_hereditarilyLt aleph0_lt_thetaCard g)
    (ord_toZFSet_mem_hereditarilyLt (domIdx g).2)
  rw [Cardinal.mk_congr (equivShrink (ℕ → ℕ)).symm]
  rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_denumerable ℕ, Cardinal.lift_id]
  exact Cardinal.aleph0_power_aleph0.le

private lemma exists_omega_submodel_chain
    {D_seq : ℕ → Set ℚ} (hD_anti : Antitone D_seq) (q : ℚ)
    (seedExtra : ZFSet.{0}) (hseed_sub : seedExtra ⊆ ZFSet.hereditarilyLt thetaCard)
    (hseed_card : seedExtra.card < Cardinal.boundingNumber)
    (stepBound : BIdx → ℕ → ℕ) :
    ∃ (μ : BIdx) (ζ_step : ℕ → BIdx) (nextInL : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (H : ℕ → Set ℚ),
      Order.IsSuccLimit μ.1 ∧
      (∀ k : ℕ, (ζ_step k).1 < μ.1) ∧
      (∀ β : Ordinal.{0}, β < μ.1 → ∃ k : ℕ, β < (ζ_step k).1) ∧
      (∀ α < Cardinal.boundingNumber.ord, α.toZFSet ∈ seedExtra → α < μ.1) ∧
      (∀ n : ℕ, H n ⊆ D_seq n ∧ (H n).Finite) ∧
      (∀ k n : ℕ, n ≤ nextInL k n ∧
        stepBound (ζ_step k) (nextInL k n) < fHat_stage μ (nextInL k n) ∧
        (k ≤ n → fHat_stage μ (nextInL k n) < g n) ∧
        (∀ y : ℚ, y ∈ D_seq (nextInL k n) → y ∈ I_set q (fHat_stage μ) →
          enumRat.symm y < fHat_stage μ (nextInL k n) → k ≤ n → y ∈ H n)) := by
  classical
  let seed0 : ZFSet.{0} := insert gammaDom seedExtra
  have hseed0_sub : seed0 ⊆ ZFSet.hereditarilyLt thetaCard := fun z hz ↦ by
    rcases ZFSet.mem_insert_iff.mp hz with rfl | hzE
    · exact gammaDom_mem_hereditarilyLt
    · exact hseed_sub hzE
  have hseed0_card : seed0.card < Cardinal.boundingNumber := by
    refine ZFSet.card_insert_le.trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_lt_boundingNumber.le hseed_card ?_)
    have h1 : (1 : Cardinal.{0}) < Cardinal.aleph0 := by norm_num
    exact h1.trans Cardinal.aleph0_lt_boundingNumber
  let Cond (N : ZFSet.{0}) : Prop :=
    ZFSet.IsElementarySubmodel N (ZFSet.hereditarilyLt thetaCard) ∧
    N.card < Cardinal.boundingNumber ∧
    gammaDom ∈ N ∧
    ∃ δ < Cardinal.boundingNumber.ord,
      ∀ γ < Cardinal.boundingNumber.ord, γ.toZFSet ∈ N ↔ γ < δ
  let N0_ex := exists_elementarySubmodel_hereditarilyLt_continuum_succ
    isRegular_boundingNumber Cardinal.aleph0_lt_boundingNumber
    Cardinal.boundingNumber_le_continuum hseed0_sub hseed0_card
  let N0 := Classical.choose N0_ex
  have hN0_spec := Classical.choose_spec N0_ex
  have hN0_cond : Cond N0 :=
    ⟨hN0_spec.1, hN0_spec.2.2.1, hN0_spec.2.1 (ZFSet.mem_insert _ _), hN0_spec.2.2.2⟩
  let stepAux (N : ZFSet.{0}) (h : Cond N) :
      {N' : ZFSet.{0} // Cond N' ∧ N ⊆ N' ∧
        h.2.2.2.choose.toZFSet ∈ N' ∧
        seqToZF (stepBound ⟨h.2.2.2.choose, h.2.2.2.choose_spec.1⟩) ∈ N'} :=
    let δ := h.2.2.2.choose
    let hδ := h.2.2.2.choose_spec.1
    let g_step := stepBound ⟨δ, hδ⟩
    let S := insert δ.toZFSet (insert (seqToZF g_step) N)
    have hS_sub : S ⊆ ZFSet.hereditarilyLt thetaCard := fun z hz ↦ by
      rcases ZFSet.mem_insert_iff.mp hz with rfl | hz1
      · exact ord_toZFSet_mem_hereditarilyLt hδ
      · rcases ZFSet.mem_insert_iff.mp hz1 with rfl | hzN
        · exact seqToZF_mem_hereditarilyLt aleph0_lt_thetaCard g_step
        · exact h.1.subset hzN
    have hS_card : S.card < Cardinal.boundingNumber := by
      have h1 : S.card ≤ (insert (seqToZF g_step) N).card + 1 := ZFSet.card_insert_le
      have h2 : (insert (seqToZF g_step) N).card ≤ N.card + 1 := ZFSet.card_insert_le
      have h1_lt : (1 : Cardinal.{0}) < Cardinal.boundingNumber :=
        (by norm_num : (1 : Cardinal.{0}) < Cardinal.aleph0).trans Cardinal.aleph0_lt_boundingNumber
      have hmid : (insert (seqToZF g_step) N).card < Cardinal.boundingNumber :=
        h2.trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_lt_boundingNumber.le h.2.1 h1_lt)
      exact h1.trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_lt_boundingNumber.le hmid h1_lt)
    let ex := exists_elementarySubmodel_hereditarilyLt_continuum_succ
      isRegular_boundingNumber Cardinal.aleph0_lt_boundingNumber
      Cardinal.boundingNumber_le_continuum hS_sub hS_card
    let N' := Classical.choose ex
    have hN' := Classical.choose_spec ex
    have hsub : N ⊆ N' := fun z hz ↦
      hN'.2.1 (ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert_of_mem _ hz))
    ⟨N', ⟨hN'.1, hN'.2.2.1, hsub h.2.2.1, hN'.2.2.2⟩, hsub,
      hN'.2.1 (ZFSet.mem_insert _ _),
      hN'.2.1 (ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert _ _))⟩
  let stepFn (N : ZFSet.{0}) : ZFSet.{0} :=
    if h : Cond N then (stepAux N h).1 else N
  let N_step : ℕ → ZFSet.{0} := Nat.rec N0 fun _ prev ↦ stepFn prev
  have hN_cond : ∀ k : ℕ, Cond (N_step k) := fun k ↦ by
    induction k with
    | zero => exact hN0_cond
    | succ k ih =>
      change Cond (stepFn (N_step k))
      dsimp only [stepFn]
      rw [dite_eq_left ih]
      exact (stepAux (N_step k) ih).2.1
  let ζ_step : ℕ → BIdx := fun k ↦
    ⟨(hN_cond k).2.2.2.choose, (hN_cond k).2.2.2.choose_spec.1⟩
  have hζ_iff : ∀ (k : ℕ) (γ : Ordinal.{0}),
      γ < Cardinal.boundingNumber.ord → (γ.toZFSet ∈ N_step k ↔ γ < (ζ_step k).1) := fun k ↦
    (hN_cond k).2.2.2.choose_spec.2
  have hstep_prop : ∀ k : ℕ, N_step k ⊆ N_step (k + 1) ∧
      (ζ_step k).1.toZFSet ∈ N_step (k + 1) ∧
      seqToZF (stepBound (ζ_step k)) ∈ N_step (k + 1) := by
    intro k
    have heq : N_step (k + 1) = (stepAux (N_step k) (hN_cond k)).1 := by
      change stepFn (N_step k) = _
      dsimp only [stepFn]
      exact dite_eq_left (hN_cond k)
    have haux := (stepAux (N_step k) (hN_cond k)).2.2
    rw [← heq] at haux
    exact haux
  have hζ_succ_lt : ∀ k : ℕ, (ζ_step k).1 < (ζ_step (k + 1)).1 := fun k ↦
    (hζ_iff (k + 1) (ζ_step k).1 (ζ_step k).2).mp (hstep_prop k).2.1
  have hζ_strictMono : StrictMono (fun k ↦ (ζ_step k).1) :=
    strictMono_nat_of_lt_succ hζ_succ_lt
  let μ_ord : Ordinal.{0} := ⨆ k : ℕ, (ζ_step k).1
  have hμ_lt : μ_ord < Cardinal.boundingNumber.ord := by
    refine Ordinal.iSup_lt_of_lt_cof ?_ (fun k ↦ (ζ_step k).2)
    rw [isRegular_boundingNumber.cof_ord, Cardinal.mk_denumerable ℕ]
    exact Cardinal.aleph0_lt_boundingNumber
  let μ : BIdx := ⟨μ_ord, hμ_lt⟩
  have hμ_bdd : BddAbove (Set.range fun k : ℕ ↦ (ζ_step k).1) :=
    ⟨Cardinal.boundingNumber.ord, by rintro _ ⟨k, rfl⟩; exact (ζ_step k).2.le⟩
  have hζ_lt_μ : ∀ k : ℕ, (ζ_step k).1 < μ.1 := fun k ↦
    (hζ_succ_lt k).trans_le (le_ciSup hμ_bdd (k + 1))
  have hμ_lim : Order.IsSuccLimit μ.1 := by
    have hnot_min : ¬ IsMin μ.1 := by
      rw [not_isMin_iff]
      exact ⟨(ζ_step 0).1, hζ_lt_μ 0⟩
    refine (Order.isSuccLimit_iff μ.1).mpr ⟨hnot_min, Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
    intro β hβ
    obtain ⟨k, hβk⟩ := (lt_ciSup_iff hμ_bdd).mp hβ
    have hsucc : Order.succ β ≤ (ζ_step k).1 := Order.succ_le_of_lt hβk
    exact hsucc.trans_lt (hζ_lt_μ k)
  have hL_inf : ∀ k : ℕ, {n : ℕ | stepBound (ζ_step k) n < fHat_stage μ n}.Infinite := by
    intro k
    let g_k := stepBound (ζ_step k)
    let ξ_k := domIdx g_k
    have hex_b : ∃ b ∈ ZFSet.hereditarilyLt thetaCard, ZFSet.pair (seqToZF g_k) b ∈ gammaDom :=
      ⟨ξ_k.1.toZFSet, ord_toZFSet_mem_hereditarilyLt ξ_k.2,
        mem_zfRangeSmall_iff.mpr ⟨g_k, rfl⟩⟩
    obtain ⟨b, hbN, hpair⟩ := exists_snd_of_pair_mem (hN_cond (k + 1)).1
      (hN_cond (k + 1)).2.2.1 (hstep_prop k).2.2 hex_b
    obtain ⟨g', hg'⟩ := mem_zfRangeSmall_iff.mp hpair
    have hgeq : g' = g_k := seqToZF_injective (ZFSet.pair_inj.mp hg').1
    subst hgeq
    have hbeq : b = ξ_k.1.toZFSet := (ZFSet.pair_inj.mp hg').2.symm
    have hξ_lt_succ : ξ_k.1 < (ζ_step (k + 1)).1 :=
      (hζ_iff (k + 1) ξ_k.1 ξ_k.2).mp (hbeq ▸ hbN)
    have hξ_lt_μ : ξ_k.1 < μ.1 := hξ_lt_succ.trans (hζ_lt_μ (k + 1))
    have hfreq : ∃ᶠ n in atTop, g_k n < fHat_stage μ n :=
      ((domIdx_spec g_k).and_eventually
        (unboundedFam_eventually_le_fHat_stage hξ_lt_μ)).mono
        fun _ ⟨h1, h2⟩ ↦ lt_of_lt_of_le h1 h2
    exact Nat.frequently_atTop_iff_infinite.mp hfreq
  let nextInL : ℕ → ℕ → ℕ :=
    fun k n ↦ sInf {m : ℕ | stepBound (ζ_step k) m < fHat_stage μ m ∧ n ≤ m}
  have hnext_spec : ∀ k n : ℕ, n ≤ nextInL k n ∧
      stepBound (ζ_step k) (nextInL k n) < fHat_stage μ (nextInL k n) := by
    intro k n
    have hne : {m : ℕ | stepBound (ζ_step k) m < fHat_stage μ m ∧ n ≤ m}.Nonempty := by
      obtain ⟨m, hmL, hnm⟩ := (hL_inf k).exists_gt n
      exact ⟨m, hmL, hnm.le⟩
    have hmem := Nat.sInf_mem hne
    exact ⟨hmem.2, hmem.1⟩
  let g : ℕ → ℕ := fun n ↦ (Finset.range (n + 1)).sup (fun k ↦ fHat_stage μ (nextInL k n)) + 1
  let H : ℕ → Set ℚ := fun n ↦ D_seq n ∩ I_set q (fHat_stage μ) ∩ {y : ℚ | enumRat.symm y < g n}
  refine ⟨μ, ζ_step, nextInL, g, H, hμ_lim, hζ_lt_μ, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    exact (lt_ciSup_iff hμ_bdd).mp hβ
  · intro α hα hmem
    have hmem0 : α.toZFSet ∈ N0 := hN0_spec.2.1 (ZFSet.mem_insert_of_mem _ hmem)
    exact ((hζ_iff 0 α hα).mp hmem0).trans (hζ_lt_μ 0)
  · intro n
    refine ⟨fun _ h ↦ h.1.1, ?_⟩
    have hfin_g : {y : ℚ | enumRat.symm y < g n}.Finite := by
      have heq : {y : ℚ | enumRat.symm y < g n} = enumRat '' (Finset.range (g n) : Set ℕ) := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_range]
        exact ⟨fun h ↦ ⟨enumRat.symm y, h, enumRat.apply_symm_apply y⟩,
          fun ⟨k, hk, hky⟩ ↦ by subst hky; simpa using hk⟩
      rw [heq]
      exact (Finset.finite_toSet _).image enumRat
    exact hfin_g.inter_of_right _
  · intro k n
    have hn := hnext_spec k n
    have hg_lt : k ≤ n → fHat_stage μ (nextInL k n) < g n := fun hkn ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := fun j ↦ fHat_stage μ (nextInL j n))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)))
    refine ⟨hn.1, hn.2, hg_lt, fun y hyD hyI hy_lt hkn ↦ ?_⟩
    exact ⟨⟨hD_anti hn.1 hyD, hyI⟩, hy_lt.trans (hg_lt hkn)⟩

/-! ### Case 1 and Case 2 verification of $mH$-separability -/

private lemma exists_local_selector_case1
    {D_seq : ℕ → Set ℚ} (hD_anti : Antitone D_seq)
    (hD_dense : ∀ n : ℕ, @Dense ℚ (basisTopology tau_b) (D_seq n)) (q : ℚ) (ρ : ℕ → Bool)
    (hq_cl : q ∈ @closure ℚ (basisTopology tau_b)
      ((⋃ n : ℕ, D_seq n ∩ annulus q n) ∩ ⋃ n : ℕ, Q_part (branchPrefix ρ n))) :
    ∃ H : ℕ → Set ℚ, (∀ n : ℕ, H n ⊆ D_seq n ∧ (H n).Finite) ∧
      (∀ W ∈ tau_b, q ∈ W → ∀ᶠ n in atTop, (W ∩ H n).Nonempty) := by
  classical
  let D : Set ℚ := ⋃ n : ℕ, D_seq n ∩ annulus q n
  let branchUnion : Set ℚ := ⋃ n : ℕ, Q_part (branchPrefix ρ n)
  have hD_props := annulus_stratified_props hD_dense q
  let 𝒲 (α : BIdx) := {U : Set ℚ // U ∈ tau_stage α ∧ q ∈ U}
  have h𝒲_lt : ∀ α : BIdx, #(𝒲 α) < Cardinal.lift.{0} Cardinal.boundingNumber := fun α ↦ by
    rw [Cardinal.lift_id]
    exact (Cardinal.mk_subtype_le_of_subset fun _ h ↦ h.1).trans_lt (card_tau_stage_lt α)
  have hex_y : ∀ (α : BIdx) (u : 𝒲 α) (n : ℕ), ∃ (y : ℚ) (ann : ℕ),
      y ∈ u.1 ∩ basicNbhd q n ∩ D ∩ branchUnion ∧
      n ≤ ann ∧ y ∈ D_seq ann ∩ annulus q ann := by
    intro α u n
    have hU_tau_b : u.1 ∈ tau_b := mem_tau_b_iff.mpr ⟨α, u.2.1⟩
    let _ : TopologicalSpace ℚ := basisTopology tau_b
    have hUn_open : IsOpen (u.1 ∩ basicNbhd q n) :=
      (isClopenBasis_tau_b.isOpen hU_tau_b).inter
        (isClopenBasis_tau_b.isOpen (tau0_sub_tau_b (basicNbhd_mem_tau0 q n)))
    obtain ⟨y, ⟨hyU, hyn⟩, hyD, hyB⟩ := mem_closure_iff.mp hq_cl (u.1 ∩ basicNbhd q n)
      hUn_open ⟨u.2.2, mem_basicNbhd_self q n⟩
    obtain ⟨ann, hn_le, hy_ann⟩ := hD_props.2.1 hyD hyn
    exact ⟨y, ann, ⟨⟨⟨hyU, hyn⟩, hyD⟩, hyB⟩, hn_le, hy_ann⟩
  choose yChoice annChoice hy_mem hann_le hy_ann using hex_y
  let bFun (α : BIdx) (u : 𝒲 α) (n : ℕ) : ℕ :=
    max (annChoice α u n + 1) (enumRat.symm (yChoice α u n) + 1)
  have hex_stepBound : ∀ α : BIdx, ∃ f : ℕ → ℕ, ∀ u : 𝒲 α, ∀ᶠ n in atTop, bFun α u n ≤ f n :=
    fun α ↦ Cardinal.exists_eventually_le_of_mk_lt_boundingNumber (bFun α) (h𝒲_lt α)
  choose stepBound hstepBound using hex_stepBound
  let seedExtra : ZFSet.{0} :=
    if h : ∃ ξ₀ : BIdx, rho_stage ξ₀ = ρ then {(Classical.choose h).1.toZFSet} else ∅
  have hseed_sub : seedExtra ⊆ ZFSet.hereditarilyLt thetaCard := by
    intro z hz
    dsimp only [seedExtra] at hz
    split_ifs at hz with hex
    · rw [ZFSet.mem_singleton] at hz
      exact hz ▸ ord_toZFSet_mem_hereditarilyLt (Classical.choose hex).2
    · exact (ZFSet.notMem_empty z hz).elim
  have hseed_card : seedExtra.card < Cardinal.boundingNumber := by
    dsimp only [seedExtra]
    split_ifs
    · rw [ZFSet.card_singleton]
      exact (by norm_num : (1 : Cardinal.{0}) < Cardinal.aleph0).trans
        Cardinal.aleph0_lt_boundingNumber
    · rw [ZFSet.card_empty]
      exact Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_boundingNumber
  obtain ⟨μ, ζ_step, nextInL, _, H, hμ_lim, _, hμ_cof, hseed_lt, hH_spec, hnext⟩ :=
    exists_omega_submodel_chain hD_anti q seedExtra hseed_sub hseed_card stepBound
  have hrho_ne : ∀ ξ : BIdx, μ.1 ≤ ξ.1 → rho_stage ξ ≠ ρ := by
    intro ξ hμξ heq
    have hex : ∃ ξ₀ : BIdx, rho_stage ξ₀ = ρ := ⟨ξ, heq⟩
    let ξ₀ := Classical.choose hex
    have hξ₀_mem : ξ₀.1.toZFSet ∈ seedExtra := by
      dsimp only [seedExtra]
      rw [dite_eq_left hex]
      exact ZFSet.mem_singleton.mpr rfl
    have hlt : ξ₀.1 < μ.1 := hseed_lt ξ₀.1 ξ₀.2 hξ₀_mem
    have hne : ξ₀ ≠ ξ := fun h ↦ not_lt_of_ge hμξ (h ▸ hlt)
    exact rho_stage_ne hne ((Classical.choose_spec hex).trans heq.symm)
  refine ⟨H, hH_spec, fun W hW hqW ↦ ?_⟩
  obtain ⟨γ, hWγ⟩ := mem_tau_b_iff.mp hW
  have hlim_b := Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_boundingNumber.le
  let γ' : BIdx := ⟨max (μ.1 + 1) γ.1, max_lt (hlim_b.add_one_lt μ.2) γ.2⟩
  have hμγ' : μ.1 < γ'.1 := (Order.lt_add_one_iff.mpr le_rfl).trans_le (le_max_left _ _)
  have hWγ' : W ∈ tau_stage γ' := tau_stage_sub (le_max_right _ _) hWγ
  obtain ⟨U, hUμ, hqU, F, hF_bounds, hring⟩ := ringRule_inductive γ' hμγ' hWγ' hqW
  obtain ⟨⟨β, hβμ⟩, hUβ⟩ := (mem_tau_stage_limit hμ_lim).mp hUμ
  obtain ⟨k, hβk⟩ := hμ_cof β hβμ
  have hUk : U ∈ tau_stage (ζ_step k) := tau_stage_sub hβk.le hUβ
  let u : 𝒲 (ζ_step k) := ⟨U, hUk, hqU⟩
  let E : Set ℚ := branchUnion ∩ ⋃ ξ ∈ F, badBranch_stage ξ
  have hE_fin : E.Finite := by
    have h_each : ∀ ξ ∈ F, (branchUnion ∩ badBranch_stage ξ).Finite := by
      intro ξ hξF
      have hne_ρ : rho_stage ξ ≠ ρ := hrho_ne ξ (hF_bounds ξ hξF).1
      have hex_diff : ∃ m₀ : ℕ, rho_stage ξ m₀ ≠ ρ m₀ := by
        by_contra! hall; exact hne_ρ (funext hall)
      obtain ⟨m₀, hm₀⟩ := hex_diff
      have hsub : branchUnion ∩ badBranch_stage ξ ⊆
          ⋃ j ∈ Finset.range (m₀ + 1), (Q_part (branchPrefix ρ j) ∩ badBranch_stage ξ) := by
        intro x ⟨hx_bu, hxB⟩
        obtain ⟨j, hxQj⟩ := Set.mem_iUnion.mp hx_bu
        have hxB' : x ∈ badBranchSet ξ (rho_stage ξ) := badBranch_stage_eq ξ ▸ hxB
        obtain ⟨r, hxQr, _⟩ := mem_badBranchSet_iff.mp hxB'
        have hteq : branchPrefix ρ j = branchPrefix (rho_stage ξ) r :=
          (mem_Q_part_iff_phiMap_eq.mp hxQj).symm.trans (mem_Q_part_iff_phiMap_eq.mp hxQr)
        have hlen : j = r := by
          have := congr_arg List.length hteq
          rwa [branchPrefix_length, branchPrefix_length] at this
        subst hlen
        have hj_lt : j < m₀ + 1 := by
          by_contra! hm₀j
          have hpref : branchPrefix ρ j <+: branchPrefix (rho_stage ξ) j :=
            hteq ▸ List.prefix_rfl
          have hm₀_lt : m₀ < (branchPrefix ρ j).length := by
            rw [branchPrefix_length]; omega
          have hget := List.IsPrefix.getElem hpref hm₀_lt
          rw [branchPrefix_getElem, branchPrefix_getElem] at hget
          exact hm₀ hget.symm
        exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr hj_lt),
          hxQj, hxB⟩
      exact ((Finset.finite_toSet (Finset.range (m₀ + 1))).biUnion fun j _ ↦
        finite_Q_part_inter_badBranch_stage (branchPrefix ρ j) ξ).subset hsub
    have hE_eq : E = ⋃ ξ ∈ F, (branchUnion ∩ badBranch_stage ξ) := by
      ext x; simp [E, Set.inter_iUnion₂]
    rw [hE_eq]
    exact (Finset.finite_toSet F).biUnion h_each
  have hex_disj : ∃ N₀ : ℕ, Disjoint (basicNbhd q N₀) (E \ {q}) := by
    have hex_e : ∀ e ∈ hE_fin.toFinset, ∃ N : ℕ, e ≠ q → e ∉ basicNbhd q N := fun e _ ↦ by
      by_cases heq : e = q
      · exact ⟨0, fun h ↦ (h heq).elim⟩
      · have hnot : e ∉ ⋂ n : ℕ, basicNbhd q n := by
          rw [iInter_basicNbhd q]; exact fun h ↦ heq (Set.mem_singleton_iff.mp h)
        simp only [Set.mem_iInter, not_forall] at hnot
        obtain ⟨N, hN⟩ := hnot
        exact ⟨N, fun _ ↦ hN⟩
    choose N_e hN_e using hex_e
    let N₀ : ℕ := hE_fin.toFinset.attach.sup fun e ↦ N_e e.1 e.2
    refine ⟨N₀, Set.disjoint_left.mpr fun e he_nbhd ⟨heE, heq⟩ ↦ ?_⟩
    have he_mem : e ∈ hE_fin.toFinset := hE_fin.mem_toFinset.mpr heE
    have hle : N_e e he_mem ≤ N₀ :=
      Finset.le_sup (f := fun x : hE_fin.toFinset ↦ N_e x.1 x.2) (Finset.mem_attach _ ⟨e, he_mem⟩)
    exact hN_e e he_mem heq (basicNbhd_anti q hle he_nbhd)
  obtain ⟨N₀, hN₀_disj⟩ := hex_disj
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hstepBound (ζ_step k) u)
  rw [Filter.eventually_atTop]
  refine ⟨max k (max N₀ N₁), fun n hn ↦ ?_⟩
  have hkn : k ≤ n := (le_max_left _ _).trans hn
  have hN₀n : N₀ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hN₁n : N₁ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨hm_ge, hm_lt, _, hm_H⟩ := hnext k n
  let m := nextInL k n
  let y := yChoice (ζ_step k) u m
  let ann := annChoice (ζ_step k) u m
  have hy_props := hy_mem (ζ_step k) u m
  have hann_ge : m ≤ ann := hann_le (ζ_step k) u m
  have hy_ann_p := hy_ann (ζ_step k) u m
  have hstep_le : bFun (ζ_step k) u m ≤ stepBound (ζ_step k) m := hN₁ m (hN₁n.trans hm_ge)
  have hy_rat_lt : enumRat.symm y < fHat_stage μ m :=
    Nat.lt_of_succ_lt (((le_max_right _ _).trans hstep_le).trans_lt hm_lt)
  have hy_Iset : y ∈ I_set q (fHat_stage μ) := by
    rw [mem_I_set_iff]
    refine ⟨ann, mem_I_slice_iff.mpr ⟨⟨enumRat.symm y, ?_, enumRat.apply_symm_apply y⟩,
      hy_ann_p.2⟩⟩
    exact hy_rat_lt.trans_le ((fHat_stage_strictMono μ).monotone hann_ge)
  have hy_H : y ∈ H n := hm_H y (hD_anti hann_ge hy_ann_p.1) hy_Iset hy_rat_lt hkn
  have hyW : y ∈ W := by
    by_contra hyW_not
    have hyB : y ∈ ⋃ ξ ∈ F, badBranch_stage ξ :=
      hring ⟨⟨hy_props.1.1.1, hy_Iset⟩, hyW_not⟩
    have hyE_diff : y ∈ E \ {q} :=
      ⟨⟨hy_props.2, hyB⟩, fun hyq ↦ by
        have hqD : y ∈ D := hy_props.1.2
        rw [hyq] at hqD
        exact hD_props.1 hqD⟩
    have hy_N₀ : y ∈ basicNbhd q N₀ := basicNbhd_anti q (hN₀n.trans hm_ge) hy_props.1.1.2
    exact Set.disjoint_left.mp hN₀_disj hy_N₀ hyE_diff
  exact ⟨y, hyW, hy_H⟩

private lemma exists_local_selector_case2
    {D_seq : ℕ → Set ℚ} (hD_anti : Antitone D_seq)
    (hD_dense : ∀ n : ℕ, @Dense ℚ (basisTopology tau_b) (D_seq n)) (q : ℚ)
    (hq_not_cl : ∀ ρ : ℕ → Bool, q ∉ @closure ℚ (basisTopology tau_b)
      ((⋃ n : ℕ, D_seq n ∩ annulus q n) ∩ ⋃ n : ℕ, Q_part (branchPrefix ρ n))) :
    ∃ H : ℕ → Set ℚ, (∀ n : ℕ, H n ⊆ D_seq n ∧ (H n).Finite) ∧
      (∀ W ∈ tau_b, q ∈ W → ∀ᶠ n in atTop, (W ∩ H n).Nonempty) := by
  classical
  let D : Set ℚ := ⋃ n : ℕ, D_seq n ∩ annulus q n
  have hD_props := annulus_stratified_props hD_dense q
  have hex_anti : ∀ (U : Set ℚ), U ∈ tau_b → q ∈ U → ∀ n : ℕ,
      ∃ A : Finset (List Bool),
        (∀ t ∈ A, (U ∩ basicNbhd q n ∩ D ∩ Q_part t).Nonempty) ∧
        IsPrefixAntiChain (A : Set (List Bool)) ∧ A.card = n := by
    intro U hU hqU n
    cases n with
    | zero => exact ⟨∅, by simp, by simp [isPrefixAntiChain_iff], rfl⟩
    | succ w =>
      let T : Set (List Bool) :=
        {t : List Bool | (U ∩ basicNbhd q (w + 1) ∩ D ∩ Q_part t).Nonempty}
      by_contra hno
      obtain ⟨F, _, hF_cov⟩ := exists_finset_branch_cover_of_no_antichain w T
        fun ⟨F, hFT, hFach, hFcard⟩ ↦ hno ⟨F, fun t ht ↦ hFT ht, hFach, hFcard⟩
      have hsub : U ∩ basicNbhd q (w + 1) ∩ D ⊆
          ⋃ ρ ∈ F, (D ∩ ⋃ k : ℕ, Q_part (branchPrefix ρ k)) := by
        intro x ⟨⟨hxU, hxn⟩, hxD⟩
        have hphi : phiMap x ∈ T := ⟨x, ⟨⟨hxU, hxn⟩, hxD⟩, phiMap_mem_Q_part x⟩
        obtain ⟨ρ, hρF, k, hkp⟩ := Set.mem_iUnion₂.mp (hF_cov hphi)
        refine Set.mem_iUnion₂.mpr ⟨ρ, hρF, hxD, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩
        rw [mem_Q_part_iff_phiMap_eq, hkp]
      let _ : TopologicalSpace ℚ := basisTopology tau_b
      have hcl_sub : @closure ℚ (basisTopology tau_b) (U ∩ basicNbhd q (w + 1) ∩ D) ⊆
          ⋃ ρ ∈ F, @closure ℚ (basisTopology tau_b) (D ∩ ⋃ k : ℕ, Q_part (branchPrefix ρ k)) := by
        refine (closure_mono hsub).trans (closure_minimal ?_ ?_)
        · intro x hx
          obtain ⟨ρ, hρF, hxρ⟩ := Set.mem_iUnion₂.mp hx
          exact Set.mem_iUnion₂.mpr ⟨ρ, hρF, subset_closure hxρ⟩
        · exact (Finset.finite_toSet F).isClosed_biUnion fun _ _ ↦ isClosed_closure
      have hq_mem := hcl_sub (closure_inter_D_mem hD_dense hU hqU (w + 1))
      obtain ⟨ρ, _, hqρ⟩ := Set.mem_iUnion₂.mp hq_mem
      exact hq_not_cl ρ hqρ
  let 𝒲 (α : BIdx) := {U : Set ℚ // U ∈ tau_stage α ∧ q ∈ U}
  have h𝒲_lt : ∀ α : BIdx, #(𝒲 α) < Cardinal.lift.{0} Cardinal.boundingNumber := fun α ↦ by
    rw [Cardinal.lift_id]
    exact (Cardinal.mk_subtype_le_of_subset fun _ h ↦ h.1).trans_lt (card_tau_stage_lt α)
  choose antiChoice hanti_mem hanti_ach hanti_card using
    fun (α : BIdx) (u : 𝒲 α) (n : ℕ) ↦ hex_anti u.1 (mem_tau_b_iff.mpr ⟨α, u.2.1⟩) u.2.2 n
  have hex_pick : ∀ (α : BIdx) (u : 𝒲 α) (n : ℕ) (t : List Bool),
      ∃ (y : ℚ) (ann : ℕ), t ∈ antiChoice α u n →
        y ∈ u.1 ∩ basicNbhd q n ∩ D ∩ Q_part t ∧
        n ≤ ann ∧ y ∈ D_seq ann ∩ annulus q ann := by
    intro α u n t
    by_cases ht : t ∈ antiChoice α u n
    · obtain ⟨y, ⟨⟨hyU, hyn⟩, hyD⟩, hyQ⟩ := hanti_mem α u n t ht
      obtain ⟨ann, hn_le, hy_ann⟩ := hD_props.2.1 hyD hyn
      exact ⟨y, ann, fun _ ↦ ⟨⟨⟨⟨hyU, hyn⟩, hyD⟩, hyQ⟩, hn_le, hy_ann⟩⟩
    · exact ⟨0, 0, fun h ↦ (ht h).elim⟩
  choose yChoice annChoice hpick_spec using hex_pick
  let bFun (α : BIdx) (u : 𝒲 α) (n : ℕ) : ℕ :=
    max ((antiChoice α u n).sup (fun t ↦ annChoice α u n t) + 1)
      ((antiChoice α u n).sup (fun t ↦ enumRat.symm (yChoice α u n t)) + 1)
  have hex_stepBound : ∀ α : BIdx, ∃ f : ℕ → ℕ, ∀ u : 𝒲 α, ∀ᶠ n in atTop, bFun α u n ≤ f n :=
    fun α ↦ Cardinal.exists_eventually_le_of_mk_lt_boundingNumber (bFun α) (h𝒲_lt α)
  choose stepBound hstepBound using hex_stepBound
  obtain ⟨μ, ζ_step, nextInL, _, H, hμ_lim, _, hμ_cof, _, hH_spec, hnext⟩ :=
    exists_omega_submodel_chain hD_anti q ∅ (fun _ hz ↦ (ZFSet.notMem_empty _ hz).elim)
      (by simp [Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_boundingNumber]) stepBound
  refine ⟨H, hH_spec, fun W hW hqW ↦ ?_⟩
  obtain ⟨γ, hWγ⟩ := mem_tau_b_iff.mp hW
  have hlim_b := Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_boundingNumber.le
  let γ' : BIdx := ⟨max (μ.1 + 1) γ.1, max_lt (hlim_b.add_one_lt μ.2) γ.2⟩
  have hμγ' : μ.1 < γ'.1 := (Order.lt_add_one_iff.mpr le_rfl).trans_le (le_max_left _ _)
  have hWγ' : W ∈ tau_stage γ' := tau_stage_sub (le_max_right _ _) hWγ
  obtain ⟨U, hUμ, hqU, F, _, hring⟩ := ringRule_inductive γ' hμγ' hWγ' hqW
  obtain ⟨⟨β, hβμ⟩, hUβ⟩ := (mem_tau_stage_limit hμ_lim).mp hUμ
  obtain ⟨k, hβk⟩ := hμ_cof β hβμ
  have hUk : U ∈ tau_stage (ζ_step k) := tau_stage_sub hβk.le hUβ
  let u : 𝒲 (ζ_step k) := ⟨U, hUk, hqU⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hstepBound (ζ_step k) u)
  rw [Filter.eventually_atTop]
  refine ⟨max k (max (F.card + 1) N₁), fun n hn ↦ ?_⟩
  have hkn : k ≤ n := (le_max_left _ _).trans hn
  have hFn : F.card + 1 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hN₁n : N₁ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨hm_ge, hm_lt, _, hm_H⟩ := hnext k n
  let m := nextInL k n
  let A := antiChoice (ζ_step k) u m
  have hcard_one : ∀ ξ ∈ F,
      (A.filter fun t ↦ t ∈ Set.range (branchPrefix (rho_stage ξ))).card ≤ 1 := by
    intro ξ _
    refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ ↦ ?_
    obtain ⟨ht₁A, j₁, rfl⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨ht₂A, j₂, rfl⟩ := Finset.mem_filter.mp ht₂
    by_contra hne
    rcases le_total j₁ j₂ with h12 | h21
    · exact isPrefixAntiChain_iff.mp (hanti_ach (ζ_step k) u m) _ ht₁A _ ht₂A hne
        (branchPrefix_isPrefix_of_le _ h12)
    · exact isPrefixAntiChain_iff.mp (hanti_ach (ζ_step k) u m) _ ht₂A _ ht₁A (Ne.symm hne)
        (branchPrefix_isPrefix_of_le _ h21)
  let bad := F.biUnion fun ξ ↦ A.filter fun t ↦ t ∈ Set.range (branchPrefix (rho_stage ξ))
  have hbad_lt : bad.card < A.card := by
    have hle1 : bad.card ≤ ∑ ξ ∈ F,
        (A.filter fun t ↦ t ∈ Set.range (branchPrefix (rho_stage ξ))).card :=
      Finset.card_biUnion_le
    have hle2 : (∑ ξ ∈ F,
        (A.filter fun t ↦ t ∈ Set.range (branchPrefix (rho_stage ξ))).card) ≤ F.card := by
      calc (∑ ξ ∈ F,
            (A.filter fun t ↦ t ∈ Set.range (branchPrefix (rho_stage ξ))).card)
          ≤ ∑ _ξ ∈ F, 1 := Finset.sum_le_sum hcard_one
        _ = F.card := by simp
    have hA_card : A.card = m := hanti_card (ζ_step k) u m
    omega
  have hex_t : (A \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : A ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact not_lt_of_ge (Finset.card_le_card hsub) hbad_lt
  obtain ⟨t, ht⟩ := hex_t
  obtain ⟨htA, ht_not_bad⟩ := Finset.mem_sdiff.mp ht
  have ht_avoid : ∀ ξ ∈ F, t ∉ Set.range (branchPrefix (rho_stage ξ)) := fun ξ hξ hmem ↦
    ht_not_bad (Finset.mem_biUnion.mpr ⟨ξ, hξ, Finset.mem_filter.mpr ⟨htA, hmem⟩⟩)
  obtain ⟨hy_mem, hann_ge_m, hy_ann_p⟩ := hpick_spec (ζ_step k) u m t htA
  let y := yChoice (ζ_step k) u m t
  let ann := annChoice (ζ_step k) u m t
  have hann_ge : m ≤ ann := hann_ge_m
  have hstep_le : bFun (ζ_step k) u m ≤ stepBound (ζ_step k) m := hN₁ m (hN₁n.trans hm_ge)
  have hann_sup : ann ≤ (antiChoice (ζ_step k) u m).sup (fun s ↦ annChoice (ζ_step k) u m s) :=
    Finset.le_sup (f := fun s ↦ annChoice (ζ_step k) u m s) htA
  have hy_sup : enumRat.symm y ≤
      (antiChoice (ζ_step k) u m).sup (fun s ↦ enumRat.symm (yChoice (ζ_step k) u m s)) :=
    Finset.le_sup (f := fun s ↦ enumRat.symm (yChoice (ζ_step k) u m s)) htA
  have hy_rat_lt : enumRat.symm y < fHat_stage μ m :=
    Nat.lt_of_succ_le ((Nat.succ_le_succ hy_sup).trans
      (((le_max_right _ _).trans hstep_le).trans_lt hm_lt).le)
  have hy_Iset : y ∈ I_set q (fHat_stage μ) := by
    rw [mem_I_set_iff]
    refine ⟨ann, mem_I_slice_iff.mpr ⟨⟨enumRat.symm y, ?_, enumRat.apply_symm_apply y⟩,
      hy_ann_p.2⟩⟩
    exact hy_rat_lt.trans_le ((fHat_stage_strictMono μ).monotone hann_ge)
  have hy_H : y ∈ H n := hm_H y (hD_anti hann_ge hy_ann_p.1) hy_Iset hy_rat_lt hkn
  have hyW : y ∈ W := by
    by_contra hyW_not
    obtain ⟨ξ, hξF, hyB⟩ := Set.mem_iUnion₂.mp (hring ⟨⟨hy_mem.1.1.1, hy_Iset⟩, hyW_not⟩)
    rw [badBranch_stage_eq] at hyB
    obtain ⟨r, hyQr, _⟩ := mem_badBranchSet_iff.mp hyB
    have hteq : t = branchPrefix (rho_stage ξ) r :=
      (mem_Q_part_iff_phiMap_eq.mp hy_mem.2).symm.trans (mem_Q_part_iff_phiMap_eq.mp hyQr)
    exact ht_avoid ξ hξF ⟨r, hteq.symm⟩
  exact ⟨y, hyW, hy_H⟩

/-! ### Main ZFC theorems: Theorem 1 and Theorem `\label{justwH}` -/

/-- The limit space $(\mathbb{Q}, \tau_{\mathfrak{b}})$ constructed in ZFC is $mH$-separable. -/
theorem isMHSeparableSpace_tau_b :
    @Topology.IsMHSeparableSpace ℚ (basisTopology tau_b) := by
  refine isMHSeparableSpace_tau_b_of_local fun D_seq hD_anti hD_dense q ↦ ?_
  by_cases hcase : ∃ ρ : ℕ → Bool, q ∈ @closure ℚ (basisTopology tau_b)
      ((⋃ n : ℕ, D_seq n ∩ annulus q n) ∩ ⋃ n : ℕ, Q_part (branchPrefix ρ n))
  · obtain ⟨ρ, hρ⟩ := hcase
    exact exists_local_selector_case1 hD_anti hD_dense q ρ hρ
  · push Not at hcase
    exact exists_local_selector_case2 hD_anti hD_dense q hcase

/-- In ZFC, there exists a countable, Hausdorff, zero-dimensional $mH$-separable space that is
not $H$-separable. -/
theorem exists_countable_t2_zeroDim_isMHSeparable_not_isHSeparable :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Countable X ∧ T2Space X ∧ ZeroDimensionalSpace X ∧
      Topology.IsMHSeparableSpace X ∧ ¬ Topology.IsHSeparableSpace X :=
  ⟨ℚ, basisTopology tau_b, inferInstance,
    isClopenBasis_tau_b.t2Space_of_tau0_subset tau0_sub_tau_b,
    isClopenBasis_tau_b.zeroDimensionalSpace,
    isMHSeparableSpace_tau_b,
    not_isHSeparableSpace_tau_b⟩

/-- In ZFC, there exists a countable, Hausdorff, zero-dimensional $wH$-separable space that is
not $H$-separable. -/
theorem exists_countable_t2_zeroDim_isWHSeparable_not_isHSeparable :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Countable X ∧ T2Space X ∧ ZeroDimensionalSpace X ∧
      Topology.IsWHSeparableSpace X ∧ ¬ Topology.IsHSeparableSpace X :=
  ⟨ℚ, basisTopology tau_b, inferInstance,
    isClopenBasis_tau_b.t2Space_of_tau0_subset tau0_sub_tau_b,
    isClopenBasis_tau_b.zeroDimensionalSpace,
    (@Topology.isWHSeparableSpace_iff ℚ (basisTopology tau_b)).mpr isMHSeparableSpace_tau_b,
    not_isHSeparableSpace_tau_b⟩

/-- In ZFC, there exists a countable $mH$-separable space that is not $H$-separable. -/
theorem exists_countable_isMHSeparable_not_isHSeparable :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Countable X ∧ Topology.IsMHSeparableSpace X ∧ ¬ Topology.IsHSeparableSpace X :=
  ⟨ℚ, basisTopology tau_b, inferInstance, isMHSeparableSpace_tau_b, not_isHSeparableSpace_tau_b⟩

end

end Papers.arxiv_2509_22590
