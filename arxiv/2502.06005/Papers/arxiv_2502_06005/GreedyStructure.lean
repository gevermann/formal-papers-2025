module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Dawson, Oleg Shuvaev, José Felipe
   Voloch, "Greedy capsets", arXiv:2502.06005, https://arxiv.org/abs/2502.06005v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06005.HyperplaneDecomp

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.AffineSpace.Restrict
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Characterization of Greedy Capsets Over $\mathbb{F}_3$

Proof of Theorem `\label{thm:main}` of Dawson–Shuvaev–Voloch (*Greedy capsets*,
`arXiv:2502.06005`):

A subset `C` of an `n`-dimensional affine space over `ZMod 3` is a greedy capset if and only if
(for `n ≥ 1`) there is a hyperplane `H₀` disjoint from `C` such that the intersections of `C` with
the two parallel hyperplanes `H₁, H₂` are greedy capsets in `H₁` and `H₂` respectively (and
equivalently `C` satisfies the recursive hyperplane structure `HasGreedyStructure C` for all
`n ≥ 0`). In particular, every greedy capset in `n`-dimensional affine space over `ZMod 3` has
cardinality `2 ^ n`.

## Main declarations

* `Papers.arxiv_2502_06005.isGreedyCapset_iff_exists_hyperplane`: hyperplane characterization of
  greedy capsets in any finite-dimensional affine space over `ZMod 3` of dimension `n + 1`.
* `Papers.arxiv_2502_06005.isGreedyCapset_iff_exists_hyperplane'`: universal parallel hyperplane
  characterization in dimension `n + 1`.
* `Papers.arxiv_2502_06005.isGreedyCapset_iff_hasGreedyStructure`: equivalence `IsGreedyCapset C ↔
  HasGreedyStructure C` across all finite dimensions `n ≥ 0`.
* `Papers.arxiv_2502_06005.IsGreedyCapset.natCard_eq`: cardinality formula
  `Nat.card C = 2 ^ Module.finrank (ZMod 3) V`.
* `Papers.arxiv_2502_06005.main_theorem_fin`: Theorem `\label{thm:main}` specialized to
  `Fin n → ZMod 3`, establishing `IsGreedyCapset C ↔ HasGreedyStructure C` and `Nat.card C = 2 ^ n`.
* `Papers.arxiv_2502_06005.isGreedyCapset_fin_succ_iff`: hyperplane decomposition of greedy
  capsets in `Fin (n + 1) → ZMod 3`.
* `Papers.arxiv_2502_06005.IsGreedyCapset.finset_card_eq`: `Finset.card` form `C.card = 2 ^ n`
  for `C : Finset (Fin n → ZMod 3)`.
* `Papers.arxiv_2502_06005.IsGreedyCapset.finsetIsCapSet`: bridge to `Finset.IsCapSet`.
* `Papers.arxiv_2502_06005.exists_ne_isGreedyCapset_fin_one`: non-uniqueness of greedy capsets
  in positive dimension.

## Source correspondence

Corresponds to Theorem `\label{thm:main}` and the non-uniqueness remark in Section 3 of
`arXiv:2502.06005v1`.

## Formalization Notes

None.
-/

public section

open AffineSubspace
open PaperLib.AffineSubspace hiding IsHyperplane
open scoped Affine

namespace Papers.arxiv_2502_06005

section MainCharacterization

variable {V P : Type*} [AddCommGroup V] [Module (ZMod 3) V] [AddTorsor V P]

private lemma isGreedyCapsetFrom_univ_compl_hyperplane [FiniteDimensional (ZMod 3) V] [Finite P]
    {k : ℕ} (hn : Module.finrank (ZMod 3) V = k + 1) {H₀ : AffineSubspace (ZMod 3) P}
    (hH₀ : H₀.IsHyperplane) {C : Set P} (hGC : IsGreedyCapsetFrom (H₀ : Set P)ᶜ C) :
    IsGreedyCapset C := by
  classical
  let instP : Fintype P := Fintype.ofFinite P
  let H₀fin : Finset P := Finset.univ.filter fun x : P ↦ x ∈ H₀
  have hH₀fin_coe : (H₀fin : Set P) = (H₀ : Set P) := by
    ext x
    simp [H₀fin]
  have hH₀fin_card : H₀fin.card = 3 ^ k := by
    have : Nonempty H₀ := hH₀.nonempty.to_subtype
    let instH₀ : Fintype H₀ := Fintype.ofFinite H₀
    have : FiniteDimensional (ZMod 3) H₀.direction :=
      Submodule.finiteDimensional_of_le (le_top : H₀.direction ≤ ⊤)
    obtain ⟨_, hfin⟩ := (isHyperplane_iff_finrank_direction_add_one_eq H₀).mp hH₀
    have hdimH₀ : Module.finrank (ZMod 3) H₀.direction = k := by omega
    have hnat : Nat.card H₀ = 3 ^ k := by
      rw [natCard_eq_pow_finrank_direction hH₀.nonempty, Nat.card_zmod, hdimH₀]
    have hbij : H₀fin.card = Fintype.card H₀ := by
      refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · rintro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩
    rw [hbij, ← Nat.card_eq_fintype_card, hnat]
  have hind : ∀ (m : ℕ) (R : Finset P), R ⊆ H₀fin → (H₀fin \ R).card = m →
      IsGreedyCapsetFrom (R : Set P)ᶜ C := by
    intro m
    induction m with
    | zero =>
      intro R hRH₀ hm
      have hsub : H₀fin ⊆ R := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm)
      have hEq : (R : Set P) = (H₀ : Set P) := by
        rw [Finset.Subset.antisymm hRH₀ hsub, hH₀fin_coe]
      rw [hEq]
      exact hGC
    | succ m' ih =>
      intro R hRH₀ hm
      have hne : (H₀fin \ R).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p, hp_mem, hp_max⟩ :=
        Finset.exists_max_image (H₀fin \ R) (lineCountIn (R : Set P)ᶜ) hne
      have hpH₀ : p ∈ H₀ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp_mem).1).2
      have hpR : p ∉ R := (Finset.mem_sdiff.mp hp_mem).2
      have hR_lt : R.card < H₀fin.card := by
        have hss : R ⊂ H₀fin := Finset.ssubset_iff_of_subset hRH₀ |>.mpr
          ⟨p, (Finset.mem_sdiff.mp hp_mem).1, hpR⟩
        exact Finset.card_lt_card hss
      have hpow_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
      have hR_lt_lines : R.card < (3 ^ Module.finrank (ZMod 3) V - 1) / 2 := by
        rw [hn]
        have hpow_succ : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
        omega
      have hposp : 0 < lineCountIn (R : Set P)ᶜ p := by
        have hle := le_lineCountIn_compl R hpR
        omega
      have hmaxp : ∀ q ∈ (R : Set P)ᶜ, lineCountIn (R : Set P)ᶜ q ≤ lineCountIn (R : Set P)ᶜ p := by
        intro q hqR
        have hqR' : q ∉ R := hqR
        by_cases hqH₀ : q ∈ H₀
        · exact hp_max q (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqH₀⟩, hqR'⟩)
        · have hinj : Set.InjOn (fun r : P ↦ line[ZMod 3, q, r]) (R : Set P) := by
            intro r₁ hr₁ r₂ hr₂ heq
            exact (injOn_affineSpan_pair_of_notMem_hyperplane hH₀ hqH₀).1
              (hH₀fin_coe ▸ hRH₀ hr₁) (hH₀fin_coe ▸ hRH₀ hr₂) heq
          have hadd := lineCountIn_compl_add_image_card R hqR'
          have himg : (R.image fun r ↦ line[ZMod 3, q, r]).card = R.card :=
            Finset.card_image_iff.mpr hinj
          have hle := le_lineCountIn_compl R hpR
          omega
      have hdiff : ((insert p R : Finset P) : Set P)ᶜ = (R : Set P)ᶜ \ {p} := by
        ext x
        simp only [Finset.coe_insert, Set.mem_compl_iff, Set.mem_insert_iff, Finset.mem_coe,
          Set.mem_sdiff, Set.mem_singleton_iff]
        tauto
      have hstep : IsGreedyStep (R : Set P)ᶜ ((insert p R : Finset P) : Set P)ᶜ :=
        isGreedyStep_iff.mpr ⟨p, hpR, hposp, hmaxp, hdiff⟩
      have hsub' : insert p R ⊆ H₀fin :=
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hp_mem).1, hRH₀⟩
      have hcard' : (H₀fin \ insert p R).card = m' := by
        have hEq : H₀fin \ insert p R = (H₀fin \ R).erase p := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [hEq, Finset.card_erase_of_mem hp_mem, hm]
        simp
      exact IsGreedyCapsetFrom.step hstep (ih (insert p R) hsub' hcard')
  have h0 : ((∅ : Finset P) : Set P)ᶜ = Set.univ := by simp
  rw [isGreedyCapset_iff, ← h0]
  exact hind (H₀fin \ ∅).card ∅ (Finset.empty_subset H₀fin) rfl

private lemma finrank_affineSpan_insert_le [FiniteDimensional (ZMod 3) V] (s : Set P)
    (hs : s.Nonempty) (p : P) :
    Module.finrank (ZMod 3) (affineSpan (ZMod 3) (insert p s)).direction ≤
      Module.finrank (ZMod 3) (affineSpan (ZMod 3) s).direction + 1 := by
  obtain ⟨a, ha⟩ := hs
  have ha_span : a ∈ affineSpan (ZMod 3) (insert p s) :=
    mem_affineSpan (ZMod 3) (Set.mem_insert_of_mem p ha)
  have hdir_le : (affineSpan (ZMod 3) (insert p s)).direction ≤
      ((ZMod 3) ∙ (p -ᵥ a)) ⊔ (affineSpan (ZMod 3) s).direction := by
    rw [direction_affineSpan, vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro v ⟨x, hx, y, hy, rfl⟩
    have hx_mem : x -ᵥ a ∈ ((ZMod 3) ∙ (p -ᵥ a)) ⊔ (affineSpan (ZMod 3) s).direction := by
      rcases hx with rfl | hx
      · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_right
          (vsub_mem_direction (mem_affineSpan (ZMod 3) hx) (mem_affineSpan (ZMod 3) ha))
    have hy_mem : y -ᵥ a ∈ ((ZMod 3) ∙ (p -ᵥ a)) ⊔ (affineSpan (ZMod 3) s).direction := by
      rcases hy with rfl | hy
      · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_right
          (vsub_mem_direction (mem_affineSpan (ZMod 3) hy) (mem_affineSpan (ZMod 3) ha))
    have hsub : x -ᵥ y = (x -ᵥ a) - (y -ᵥ a) := (vsub_sub_vsub_cancel_right x y a).symm
    change x -ᵥ y ∈ ((ZMod 3) ∙ (p -ᵥ a)) ⊔ (affineSpan (ZMod 3) s).direction
    rw [hsub]
    exact Submodule.sub_mem _ hx_mem hy_mem
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    ((ZMod 3) ∙ (p -ᵥ a)) (affineSpan (ZMod 3) s).direction
  have hsing : Module.finrank (ZMod 3) ((ZMod 3) ∙ (p -ᵥ a)) ≤ 1 := by
    by_cases hv : p -ᵥ a = 0
    · rw [hv, Submodule.span_zero_singleton, finrank_bot]
      exact Nat.zero_le 1
    · rw [finrank_span_singleton hv]
  have hmono := Submodule.finrank_mono hdir_le
  omega

private lemma exists_eq_of_step_le_one (f : ℕ → ℕ) {N k : ℕ} (hN : 1 ≤ N) (hf1 : f 1 ≤ k)
    (hfN : k ≤ f N) (hstep : ∀ i, 1 ≤ i → i < N → f (i + 1) ≤ f i + 1) :
    ∃ i₀, 1 ≤ i₀ ∧ i₀ ≤ N ∧ f i₀ = k := by
  classical
  have hex : ∃ i, 1 ≤ i ∧ i ≤ N ∧ k ≤ f i := ⟨N, hN, le_rfl, hfN⟩
  let i₀ := Nat.find hex
  have hi₀ : 1 ≤ i₀ ∧ i₀ ≤ N ∧ k ≤ f i₀ := Nat.find_spec hex
  refine ⟨i₀, hi₀.1, hi₀.2.1, ?_⟩
  rcases eq_or_lt_of_le hi₀.1 with h1 | hgt1
  · have h1' : i₀ = 1 := h1.symm
    rw [h1'] at hi₀ ⊢
    exact le_antisymm hf1 hi₀.2.2
  · obtain ⟨m, hm⟩ : ∃ m, i₀ = m + 1 := ⟨i₀ - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hmN : m < N := by omega
    have hmlt : f m < k := by
      by_contra hge
      push Not at hge
      have hfind := Nat.find_min hex (m := m) (by omega)
      exact hfind ⟨hm1, hmN.le, hge⟩
    have hs := hstep m hm1 hmN
    have hk_le : k ≤ f (m + 1) := hm ▸ hi₀.2.2
    rw [hm]
    omega

/-- **Theorem, Hyperplane Characterization in Dimension `n + 1`**:
A subset `C` of an `(n + 1)`-dimensional affine space `P` over `ZMod 3` is a greedy capset if and
only if there exist a hyperplane `H₀` disjoint from `C` and its two parallel hyperplanes `H₁, H₂`
such that `Subtype.val ⁻¹' C` is a greedy capset in `H₁` and in `H₂`. -/
theorem isGreedyCapset_iff_exists_hyperplane [FiniteDimensional (ZMod 3) V] [Finite P]
    {n : ℕ} (hn : Module.finrank (ZMod 3) V = n + 1) (C : Set P) :
    IsGreedyCapset C ↔
      ∃ (H₀ H₁ H₂ : AffineSubspace (ZMod 3) P)
        (_ : H₀.IsHyperplane) (hH₁ : H₁.IsHyperplane) (hH₂ : H₂.IsHyperplane),
        H₀ ∥ H₁ ∧ H₀ ∥ H₂ ∧ H₀ ≠ H₁ ∧ H₀ ≠ H₂ ∧ H₁ ≠ H₂ ∧
        Disjoint C H₀ ∧
        (let _ : Nonempty H₁ := hH₁.nonempty.to_subtype
         IsGreedyCapset (Subtype.val ⁻¹' C : Set H₁)) ∧
        (let _ : Nonempty H₂ := hH₂.nonempty.to_subtype
         IsGreedyCapset (Subtype.val ⁻¹' C : Set H₂)) := by
  classical
  refine ⟨fun hC ↦ ?_,
    fun ⟨H₀, H₁, H₂, hH₀, hH₁, hH₂, h01, h02, hne01, hne02, hne12, hdisj, hG1, hG2⟩ ↦ ?_⟩
  · obtain ⟨N, S, hS0, hSsteps, hSN, hCcap⟩ := isGreedyCapset_iff_exists_seq.mp hC
    have hN_pos : 1 ≤ N := by
      by_contra hN0
      have hN0' : N = 0 := by omega
      subst hN0'
      have hSuniv : S 0 = Set.univ := hS0
      rw [hSN] at hSuniv
      let p₀ : P := Classical.arbitrary P
      have hnebot : (⊤ : Submodule (ZMod 3) V) ≠ ⊥ := fun hbot ↦ by
        have h0 : Module.finrank (ZMod 3) V = 0 := by
          rw [← finrank_top (ZMod 3) V, hbot, finrank_bot]
        omega
      obtain ⟨v, _, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnebot
      have hqp : v +ᵥ p₀ ≠ p₀ := fun heq ↦ hv0 (by rw [← vadd_vsub v p₀, heq, vsub_self])
      exact (isCapset_iff.mp hCcap) _ (isLine_affineSpan_pair hqp.symm)
        (fun x _ ↦ hSuniv ▸ Set.mem_univ x)
    have hrem : ∀ i ≤ N, ∃ R : Finset P, R.card = i ∧ S i = (R : Set P)ᶜ := by
      intro i
      induction i with
      | zero =>
        intro _
        exact ⟨∅, Finset.card_empty, by simp [hS0]⟩
      | succ m ih =>
        intro hmN
        obtain ⟨R, hRcard, hRS⟩ := ih (by omega)
        obtain ⟨p, hpS, _, _, hdiff⟩ := isGreedyStep_iff.mp (hSsteps m (by omega))
        have hpR : p ∉ R := by
          rw [hRS] at hpS
          exact hpS
        refine ⟨insert p R, Finset.card_insert_of_notMem hpR ▸ by omega, ?_⟩
        rw [hdiff, hRS]
        ext x
        simp only [Finset.coe_insert, Set.mem_compl_iff, Set.mem_insert_iff, Finset.mem_coe,
          Set.mem_sdiff, Set.mem_singleton_iff]
        tauto
    choose R hRcard hRS using hrem
    let R' : ℕ → Finset P := fun i ↦ if h : i ≤ N then R i h else R N le_rfl
    have hR'card : ∀ i ≤ N, (R' i).card = i := fun i hi ↦ by simp [R', hi, hRcard i hi]
    have hR'S : ∀ i ≤ N, S i = (R' i : Set P)ᶜ := fun i hi ↦ by simp [R', hi, hRS i hi]
    have hR'step : ∀ i, i < N → ∃ p : P, p ∉ R' i ∧ R' (i + 1) = insert p (R' i) := by
      intro i hi
      obtain ⟨p, hpS, _, _, hdiff⟩ := isGreedyStep_iff.mp (hSsteps i hi)
      have hpR : p ∉ R' i := by
        rw [hR'S i hi.le] at hpS
        exact hpS
      refine ⟨p, hpR, ?_⟩
      ext x
      have hcomp : ((R' (i + 1) : Finset P) : Set P)ᶜ = (insert p (R' i : Set P))ᶜ := by
        rw [← hR'S (i + 1) hi, hdiff, hR'S i hi.le]
        ext y
        simp only [Set.mem_sdiff, Set.mem_compl_iff, Finset.mem_coe, Set.mem_singleton_iff,
          Set.mem_insert_iff]
        tauto
      have hx := Set.ext_iff.mp hcomp x
      simp only [Set.mem_compl_iff, Finset.mem_coe, Set.mem_insert_iff, not_or] at hx
      rw [Finset.mem_insert]
      tauto
    have hR_mono : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ N → (R' a : Set P) ⊆ R' b := by
      intro a b hab
      induction hab with
      | refl => intro _; exact Set.Subset.rfl
      | @step m _ ih =>
        intro hmN x hx
        obtain ⟨p, _, hstep⟩ := hR'step m hmN
        rw [hstep]
        exact Finset.mem_insert_of_mem (ih (Nat.le_of_succ_le hmN) hx)
    let A : ℕ → AffineSubspace (ZMod 3) P := fun i ↦ affineSpan (ZMod 3) (R' i : Set P)
    have hA_ne : ∀ i, 1 ≤ i → i ≤ N → (A i : Set P).Nonempty := by
      intro i hi1 hiN
      have hpos : 0 < (R' i).card := by rw [hR'card i hiN]; omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      exact ⟨p, mem_affineSpan (ZMod 3) hp⟩
    have hA1 : Module.finrank (ZMod 3) (A 1).direction ≤ n := by
      have hcard1 : (R' 1).card = 1 := hR'card 1 hN_pos
      obtain ⟨p₁, hp₁⟩ := Finset.card_eq_one.mp hcard1
      have hdir : (A 1).direction = ⊥ := by
        simp [A, hp₁]
      rw [hdir, finrank_bot]
      exact Nat.zero_le n
    have hAN : n ≤ Module.finrank (ZMod 3) (A N).direction := by
      by_contra hlt
      push Not at hlt
      have hltV : Module.finrank (ZMod 3) (A N).direction < Module.finrank (ZMod 3) V := by
        omega
      obtain ⟨H, hH, hANH⟩ := exists_hyperplane_ge_of_finrank_lt (hA_ne N hN_pos le_rfl) hltV
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · obtain ⟨_, hfinH⟩ := (isHyperplane_iff_finrank_direction_add_one_eq H).mp hH
        have hdimH : Module.finrank (ZMod 3) H.direction = 0 := by omega
        have hdimAN : Module.finrank (ZMod 3) (A N).direction = 0 := by omega
        have hEqDir : (A N).direction = H.direction :=
          Submodule.eq_of_le_of_finrank_eq (direction_le hANH) (hdimAN.trans hdimH.symm)
        obtain ⟨p, hp⟩ := hA_ne N hN_pos le_rfl
        have hEqSub : A N = H := ext_of_direction_eq hEqDir ⟨p, hp, hANH hp⟩
        obtain ⟨q, hqH⟩ := hH.nonempty
        have hqAN : q ∈ A N := hEqSub ▸ hqH
        have hspan1 : A 1 ≤ A N := affineSpan_mono (ZMod 3) (hR_mono hN_pos le_rfl)
        have hcardH : Nat.card H = 1 := by
          have : Nonempty H := hH.nonempty.to_subtype
          have : FiniteDimensional (ZMod 3) H.direction :=
            Submodule.finiteDimensional_of_le (le_top : H.direction ≤ ⊤)
          rw [natCard_eq_pow_finrank_direction hH.nonempty, hdimH, pow_zero]
        have hcardR1 : (R' 1).card = 1 := hR'card 1 hN_pos
        omega
      · have hdim2 : 2 ≤ Module.finrank (ZMod 3) V := by omega
        obtain ⟨L, hL, hdLH⟩ := exists_line_disjoint_hyperplane hH hdim2
        have hLC : (L : Set P) ⊆ C := by
          intro x hxL
          rw [← hSN, hR'S N le_rfl]
          intro hxRN
          have hxH : x ∈ H := hANH (mem_affineSpan (ZMod 3) hxRN)
          exact Set.disjoint_left.mp hdLH hxL hxH
        exact (isCapset_iff.mp hCcap) L hL hLC
    have hAstep : ∀ i, 1 ≤ i → i < N →
        Module.finrank (ZMod 3) (A (i + 1)).direction ≤
          Module.finrank (ZMod 3) (A i).direction + 1 := by
      intro i hi1 hiN
      obtain ⟨p, _, hRstep⟩ := hR'step i hiN
      have hsub_ins : insert p (R' i : Set P) ⊆ insert p (A i : Set P) :=
        Set.insert_subset_insert (subset_affineSpan (ZMod 3) (R' i : Set P))
      have hspan_le : A (i + 1) ≤ affineSpan (ZMod 3) (insert p (A i : Set P)) := by
        dsimp only [A]
        rw [hRstep, Finset.coe_insert]
        exact affineSpan_mono (ZMod 3) hsub_ins
      have : FiniteDimensional (ZMod 3)
          (affineSpan (ZMod 3) (insert p (A i : Set P))).direction :=
        Submodule.finiteDimensional_of_le le_top
      have hdir_le : Module.finrank (ZMod 3) (A (i + 1)).direction ≤
          Module.finrank (ZMod 3) (affineSpan (ZMod 3) (insert p (A i : Set P))).direction :=
        Submodule.finrank_mono (direction_le hspan_le)
      have hle := finrank_affineSpan_insert_le (A i : Set P) (hA_ne i hi1 hiN.le) p
      rw [affineSpan_coe] at hle
      exact hdir_le.trans hle
    obtain ⟨i₀, hi₀1, hi₀N, hdim_i₀⟩ :=
      exists_eq_of_step_le_one (fun i ↦ Module.finrank (ZMod 3) (A i).direction)
        hN_pos hA1 hAN hAstep
    let H₀ := A i₀
    have hdimH₀ : Module.finrank (ZMod 3) H₀.direction + 1 = Module.finrank (ZMod 3) V := by
      dsimp only [H₀]
      rw [hdim_i₀, hn]
    have hH₀ : H₀.IsHyperplane :=
      (isHyperplane_iff_finrank_direction_add_one_eq H₀).mpr ⟨hA_ne i₀ hi₀1 hi₀N, hdimH₀⟩
    obtain ⟨H₁, H₂, hH₁, hH₂, h01, h02, hne01, hne02, hne12, hd01, hd02, hd12, huniv, _⟩ :=
      exists_parallel_hyperplane_pair hH₀
    have hdich : ∀ i, i₀ ≤ i → i ≤ N → (R' i : Set P) ⊆ H₀ ∨ (H₀ : Set P) ⊆ R' i := by
      intro i hi₀ hiN
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi₀
      clear hi₀
      induction d with
      | zero =>
        exact Or.inl (subset_affineSpan (ZMod 3) (R' i₀ : Set P))
      | succ d' ihd =>
        rcases ihd (by omega) with hsub | hsup
        · by_cases hH₀sub : (H₀ : Set P) ⊆ R' (i₀ + d')
          · exact Or.inr (hH₀sub.trans (hR_mono (Nat.le_succ _) hiN))
          · rw [Set.not_subset] at hH₀sub
            obtain ⟨p₀, hp₀H₀, hp₀R⟩ := hH₀sub
            have hp₀R' : p₀ ∉ R' (i₀ + d') := hp₀R
            have hspan_le : H₀ ≤ affineSpan (ZMod 3) (R' (i₀ + d') : Set P) :=
              affineSpan_mono (ZMod 3) (hR_mono (Nat.le_add_right i₀ d') (by omega))
            obtain ⟨pstar, ⟨hpstarS, hpstarH₀⟩, hlt_star⟩ :=
              exists_gt_lineCountIn_of_subset_hyperplane hH₀ (R' (i₀ + d')) hsub hspan_le
                hp₀H₀ hp₀R'
            obtain ⟨p, hpS, _, hmax, hdiff⟩ :=
              isGreedyStep_iff.mp (hSsteps (i₀ + d') (by omega))
            have hSm : S (i₀ + d') = (R' (i₀ + d') : Set P)ᶜ := hR'S (i₀ + d') (by omega)
            rw [hSm] at hpS hmax hdiff
            have hpR' : p ∉ R' (i₀ + d') := hpS
            have hmax_lt : (3 ^ Module.finrank (ZMod 3) V - 1) / 2 - (R' (i₀ + d')).card <
                lineCountIn (R' (i₀ + d') : Set P)ᶜ p :=
              lt_of_lt_of_le hlt_star (hmax pstar hpstarS)
            have hpH₀ : p ∈ H₀ := by
              by_contra hpnotH₀
              have hinj : Set.InjOn (fun q : P ↦ line[ZMod 3, p, q]) (R' (i₀ + d') : Set P) := by
                intro q₁ hq₁ q₂ hq₂ heq
                exact (injOn_affineSpan_pair_of_notMem_hyperplane hH₀ hpnotH₀).1
                  (hsub hq₁) (hsub hq₂) heq
              have hadd := lineCountIn_compl_add_image_card (R' (i₀ + d')) hpR'
              have himg : ((R' (i₀ + d')).image fun q ↦ line[ZMod 3, p, q]).card =
                  (R' (i₀ + d')).card := Finset.card_image_iff.mpr hinj
              omega
            obtain ⟨p', hp'R, hRstep⟩ := hR'step (i₀ + d') (by omega)
            have hp_eq : p' = p := by
              have h1 : (insert p' (R' (i₀ + d') : Set P))ᶜ =
                  (R' (i₀ + d') : Set P)ᶜ \ {p} := by
                rw [← Finset.coe_insert, ← hRstep, ← hR'S (i₀ + d' + 1) hiN, hdiff]
              have hp'mem : p' ∉ (R' (i₀ + d') : Set P)ᶜ \ {p} := by
                rw [← h1]
                simp
              rw [Set.mem_sdiff, not_and, not_not] at hp'mem
              exact hp'mem hp'R
            refine Or.inl ?_
            have hcoe : ((R' (i₀ + (d' + 1)) : Finset P) : Set P) =
                insert p (R' (i₀ + d') : Set P) := by
              change ((R' (i₀ + d' + 1) : Finset P) : Set P) = _
              rw [hRstep, hp_eq, Finset.coe_insert]
            change ((R' (i₀ + (d' + 1)) : Finset P) : Set P) ⊆ H₀
            rw [hcoe]
            exact Set.insert_subset hpH₀ hsub
        · exact Or.inr (hsup.trans (hR_mono (Nat.le_succ _) hiN))
    have hH₀_sub_RN : (H₀ : Set P) ⊆ R' N := by
      rcases hdich N hi₀N le_rfl with hsub | hsup
      · by_contra hnot
        rw [Set.not_subset] at hnot
        obtain ⟨p₀, hp₀H₀, hp₀R⟩ := hnot
        have hspan_le : H₀ ≤ affineSpan (ZMod 3) (R' N : Set P) :=
          affineSpan_mono (ZMod 3) (hR_mono hi₀N le_rfl)
        obtain ⟨pstar, ⟨hpstarS, _⟩, hlt_star⟩ :=
          exists_gt_lineCountIn_of_subset_hyperplane hH₀ (R' N) hsub hspan_le hp₀H₀ hp₀R
        have hpstarC : pstar ∈ C := by
          rw [← hSN, hR'S N le_rfl]
          exact hpstarS
        have hzero : lineCountIn (R' N : Set P)ᶜ pstar = 0 := by
          rw [← hR'S N le_rfl, hSN]
          exact (isCapset_iff_forall_lineCountIn_eq_zero.mp hCcap) pstar hpstarC
        omega
      · exact hsup
    have hex_i₁ : ∃ i, (H₀ : Set P) ⊆ R' i := ⟨N, hH₀_sub_RN⟩
    let i₁ := Nat.find hex_i₁
    have hi₁_spec : (H₀ : Set P) ⊆ R' i₁ := Nat.find_spec hex_i₁
    have hi₁N : i₁ ≤ N := Nat.find_min' hex_i₁ hH₀_sub_RN
    have hi₁_pos : 1 ≤ i₁ := by
      by_contra h0
      have h0' : i₁ = 0 := by omega
      have hR0 : R' 0 = ∅ := Finset.card_eq_zero.mp (hR'card 0 (Nat.zero_le N))
      obtain ⟨x₀, hx₀⟩ := hH₀.nonempty
      have hxR0 := hi₁_spec hx₀
      rw [h0', hR0] at hxR0
      exact Finset.notMem_empty x₀ hxR0
    have hRi₁_sub : (R' i₁ : Set P) ⊆ H₀ := by
      rcases le_or_gt i₁ i₀ with hle | hlt
      · exact (hR_mono hle hi₀N).trans (subset_affineSpan (ZMod 3) (R' i₀ : Set P))
      · obtain ⟨m, hm⟩ : ∃ m, i₁ = m + 1 := ⟨i₁ - 1, by omega⟩
        have hm_not : ¬ ((H₀ : Set P) ⊆ R' m) := Nat.find_min hex_i₁ (by omega)
        have hsub_m : (R' m : Set P) ⊆ H₀ :=
          (hdich m (by omega) (by omega)).resolve_right hm_not
        obtain ⟨p₀, hp₀H₀, hp₀R⟩ := Set.not_subset.mp hm_not
        have hspan_le : H₀ ≤ affineSpan (ZMod 3) (R' m : Set P) :=
          affineSpan_mono (ZMod 3) (hR_mono (by omega) (by omega))
        obtain ⟨pstar, ⟨hpstarS, _⟩, hlt_star⟩ :=
          exists_gt_lineCountIn_of_subset_hyperplane hH₀ (R' m) hsub_m hspan_le hp₀H₀ hp₀R
        obtain ⟨p, hpS, _, hmax, hdiff⟩ := isGreedyStep_iff.mp (hSsteps m (by omega))
        have hSm : S m = (R' m : Set P)ᶜ := hR'S m (by omega)
        rw [hSm] at hpS hmax hdiff
        have hpR' : p ∉ R' m := hpS
        have hmax_lt : (3 ^ Module.finrank (ZMod 3) V - 1) / 2 - (R' m).card <
            lineCountIn (R' m : Set P)ᶜ p :=
          lt_of_lt_of_le hlt_star (hmax pstar hpstarS)
        have hpH₀ : p ∈ H₀ := by
          by_contra hpnotH₀
          have hinj : Set.InjOn (fun q : P ↦ line[ZMod 3, p, q]) (R' m : Set P) := by
            intro q₁ hq₁ q₂ hq₂ heq
            exact (injOn_affineSpan_pair_of_notMem_hyperplane hH₀ hpnotH₀).1
              (hsub_m hq₁) (hsub_m hq₂) heq
          have hadd := lineCountIn_compl_add_image_card (R' m) hpR'
          have himg : ((R' m).image fun q ↦ line[ZMod 3, p, q]).card = (R' m).card :=
            Finset.card_image_iff.mpr hinj
          omega
        obtain ⟨p', hp'R, hRstep⟩ := hR'step m (by omega)
        have hp_eq : p' = p := by
          have h1 : (insert p' (R' m : Set P))ᶜ = (R' m : Set P)ᶜ \ {p} := by
            rw [← Finset.coe_insert, ← hRstep, ← hR'S (m + 1) (by omega), hdiff]
          have hp'mem : p' ∉ (R' m : Set P)ᶜ \ {p} := by
            rw [← h1]
            simp
          rw [Set.mem_sdiff, not_and, not_not] at hp'mem
          exact hp'mem hp'R
        rw [hm]
        have hcoe : ((R' (m + 1) : Finset P) : Set P) = insert p (R' m : Set P) := by
          rw [hRstep, hp_eq, Finset.coe_insert]
        change ((R' (m + 1) : Finset P) : Set P) ⊆ H₀
        rw [hcoe]
        exact Set.insert_subset hpH₀ hsub_m
    have hSi₁ : S i₁ = (H₁ : Set P) ∪ H₂ := by
      rw [hR'S i₁ hi₁N, Set.Subset.antisymm hRi₁_sub hi₁_spec]
      ext x
      have hxuniv : x ∈ (H₀ : Set P) ∪ H₁ ∪ H₂ := huniv.symm ▸ Set.mem_univ x
      simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_union] at hxuniv ⊢
      refine ⟨fun hx0 ↦ ?_, fun h12 hx0 ↦ ?_⟩
      · rcases hxuniv with (h0 | h1) | h2
        · exact absurd h0 hx0
        · exact Or.inl h1
        · exact Or.inr h2
      · rcases h12 with h1 | h2
        · exact Set.disjoint_left.mp hd01 hx0 h1
        · exact Set.disjoint_left.mp hd02 hx0 h2
    have hCsub : C ⊆ (H₁ : Set P) ∪ H₂ := by
      rw [← hSN, hR'S N le_rfl]
      intro x hxRN
      have hxnot0 : x ∉ H₀ := fun hx0 ↦ hxRN (hH₀_sub_RN hx0)
      have hxuniv : x ∈ (H₀ : Set P) ∪ H₁ ∪ H₂ := huniv.symm ▸ Set.mem_univ x
      rcases hxuniv with (h0 | h1) | h2
      · exact absurd h0 hxnot0
      · exact Or.inl h1
      · exact Or.inr h2
    have hrem_seq : IsGreedyCapsetFrom ((H₁ : Set P) ∪ H₂) C := by
      refine isGreedyCapsetFrom_iff_exists_seq.mpr
        ⟨N - i₁, fun j ↦ S (i₁ + j), by simp [hSi₁], fun j hj ↦ ?_,
          by dsimp only; rw [Nat.add_sub_of_le hi₁N, hSN], hCcap⟩
      simpa [Nat.add_assoc] using hSsteps (i₁ + j) (by omega)
    let _ : Nonempty H₁ := hH₁.nonempty.to_subtype
    let _ : Nonempty H₂ := hH₂.nonempty.to_subtype
    have hdisjC : Disjoint C H₀ := Set.disjoint_left.mpr fun x hxC hx0 ↦ by
      rcases hCsub hxC with hx1 | hx2
      · exact Set.disjoint_left.mp hd01 hx0 hx1
      · exact Set.disjoint_left.mp hd02 hx0 hx2
    have hG12 := (isGreedyCapsetFrom_union_iff hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12
      Set.Subset.rfl hCsub).mp hrem_seq
    have hpreH₁ : (Subtype.val ⁻¹' ((H₁ : Set P) ∪ H₂) : Set H₁) = Set.univ := by
      ext x
      simp
    have hpreH₂ : (Subtype.val ⁻¹' ((H₁ : Set P) ∪ H₂) : Set H₂) = Set.univ := by
      ext x
      simp
    rw [hpreH₁] at hG12
    rw [hpreH₂] at hG12
    exact ⟨H₀, H₁, H₂, hH₀, hH₁, hH₂, h01, h02, hne01, hne02, hne12, hdisjC,
      isGreedyCapset_iff.mpr hG12.1, isGreedyCapset_iff.mpr hG12.2⟩
  · obtain ⟨_, _, hd12, huniv⟩ :=
      parallel_hyperplane_trichotomy hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12
    let _ : Nonempty H₁ := hH₁.nonempty.to_subtype
    let _ : Nonempty H₂ := hH₂.nonempty.to_subtype
    have hCsub : C ⊆ (H₁ : Set P) ∪ H₂ := by
      intro x hxC
      have hxuniv : x ∈ (H₀ : Set P) ∪ H₁ ∪ H₂ := huniv.symm ▸ Set.mem_univ x
      rcases hxuniv with (h0 | h1) | h2
      · exact absurd h0 (Set.disjoint_left.mp hdisj hxC)
      · exact Or.inl h1
      · exact Or.inr h2
    have hpreH₁ : (Subtype.val ⁻¹' ((H₁ : Set P) ∪ H₂) : Set H₁) = Set.univ := by
      ext x; simp
    have hpreH₂ : (Subtype.val ⁻¹' ((H₁ : Set P) ∪ H₂) : Set H₂) = Set.univ := by
      ext x; simp
    have hfromUnion : IsGreedyCapsetFrom ((H₁ : Set P) ∪ H₂) C := by
      refine (isGreedyCapsetFrom_union_iff hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12
        Set.Subset.rfl hCsub).mpr ⟨?_, ?_⟩
      · rw [hpreH₁]
        exact isGreedyCapset_iff.mp hG1
      · rw [hpreH₂]
        exact isGreedyCapset_iff.mp hG2
    have hcomplEq : (H₀ : Set P)ᶜ = (H₁ : Set P) ∪ H₂ := by
      obtain ⟨hd01, hd02, _, _⟩ :=
        parallel_hyperplane_trichotomy hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12
      ext x
      have hxuniv : x ∈ (H₀ : Set P) ∪ H₁ ∪ H₂ := huniv.symm ▸ Set.mem_univ x
      simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_union] at hxuniv ⊢
      refine ⟨fun hx0 ↦ ?_, fun h12 hx0 ↦ ?_⟩
      · rcases hxuniv with (h0 | h1) | h2
        · exact absurd h0 hx0
        · exact Or.inl h1
        · exact Or.inr h2
      · rcases h12 with h1 | h2
        · exact Set.disjoint_left.mp hd01 hx0 h1
        · exact Set.disjoint_left.mp hd02 hx0 h2
    rw [← hcomplEq] at hfromUnion
    exact isGreedyCapsetFrom_univ_compl_hyperplane hn hH₀ hfromUnion

/-- Universal parallel hyperplane form of Theorem `\label{thm:main}` in dimension `n + 1`. -/
theorem isGreedyCapset_iff_exists_hyperplane' [FiniteDimensional (ZMod 3) V] [Finite P]
    {n : ℕ} (hn : Module.finrank (ZMod 3) V = n + 1) (C : Set P) :
    IsGreedyCapset C ↔
      ∃ H₀ : AffineSubspace (ZMod 3) P, H₀.IsHyperplane ∧ Disjoint C H₀ ∧
        ∀ H : AffineSubspace (ZMod 3) P, (hH : H.IsHyperplane) → H₀ ∥ H → H ≠ H₀ →
          let _ : Nonempty H := hH.nonempty.to_subtype
          IsGreedyCapset (Subtype.val ⁻¹' C : Set H) := by
  rw [isGreedyCapset_iff_exists_hyperplane hn C]
  refine ⟨fun ⟨H₀, H₁, H₂, hH₀, hH₁, hH₂, h01, h02, hne01, hne02, hne12, hdisj, hG1, hG2⟩ ↦ ?_,
    fun ⟨H₀, hH₀, hdisj, hforall⟩ ↦ ?_⟩
  · refine ⟨H₀, hH₀, hdisj, fun H hH h0H hne ↦ ?_⟩
    obtain ⟨K₁, K₂, _, _, _, _, _, _, _, _, _, _, _, huniq⟩ :=
      exists_parallel_hyperplane_pair hH₀
    have hmem : ∀ A : AffineSubspace (ZMod 3) P, A.IsHyperplane → H₀ ∥ A → A ≠ H₀ →
        A = K₁ ∨ A = K₂ := fun A hA h0A hneA ↦ by
      rcases huniq A hA h0A with rfl | rfl | rfl
      · exact absurd rfl hneA
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hmem H₁ hH₁ h01 hne01.symm with rfl | rfl <;>
      rcases hmem H₂ hH₂ h02 hne02.symm with rfl | rfl
    · exact absurd rfl hne12
    · rcases hmem H hH h0H hne with rfl | rfl
      · exact hG1
      · exact hG2
    · rcases hmem H hH h0H hne with rfl | rfl
      · exact hG2
      · exact hG1
    · exact absurd rfl hne12
  · obtain ⟨H₁, H₂, hH₁, hH₂, h01, h02, hne01, hne02, hne12, _, _, _, _, _⟩ :=
      exists_parallel_hyperplane_pair hH₀
    exact ⟨H₀, H₁, H₂, hH₀, hH₁, hH₂, h01, h02, hne01, hne02, hne12, hdisj,
      hforall H₁ hH₁ h01 hne01.symm, hforall H₂ hH₂ h02 hne02.symm⟩

private lemma isGreedyCapset_iff_hasGreedyStructure_aux :
    ∀ (n : ℕ) {V P : Type*} [AddCommGroup V] [Module (ZMod 3) V] [AddTorsor V P]
      [FiniteDimensional (ZMod 3) V] [Finite P],
      Module.finrank (ZMod 3) V = n → ∀ C : Set P, IsGreedyCapset C ↔ HasGreedyStructure C
  | 0, _, _, _, _, _, _, _, hn, C => by
    rw [isGreedyCapset_of_finrank_eq_zero hn, hasGreedyStructure_zero_iff hn]
  | m + 1, _, _, _, _, _, _, _, hn, C => by
    rw [isGreedyCapset_iff_exists_hyperplane' hn C, hasGreedyStructure_succ_iff hn]
    refine exists_congr fun H₀ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun H hH ↦ forall₂_congr fun _ _ ↦ ?_
    let _ : Nonempty H := hH.nonempty.to_subtype
    have : FiniteDimensional (ZMod 3) H.direction :=
      Submodule.finiteDimensional_of_le (le_top : H.direction ≤ ⊤)
    obtain ⟨_, hfin⟩ := (isHyperplane_iff_finrank_direction_add_one_eq H).mp hH
    exact isGreedyCapset_iff_hasGreedyStructure_aux m (by omega) (Subtype.val ⁻¹' C : Set H)

/-- **Theorem**: A subset `C` of a finite-dimensional affine space over
`ZMod 3` is a greedy capset if and only if it has the recursive hyperplane-removal structure
`HasGreedyStructure C`. -/
theorem isGreedyCapset_iff_hasGreedyStructure [FiniteDimensional (ZMod 3) V] [Finite P]
    (C : Set P) :
    IsGreedyCapset C ↔ HasGreedyStructure C :=
  isGreedyCapset_iff_hasGreedyStructure_aux (Module.finrank (ZMod 3) V) rfl C

private lemma natCard_greedyCapset_aux :
    ∀ (n : ℕ) {V P : Type*} [AddCommGroup V] [Module (ZMod 3) V] [AddTorsor V P]
      [FiniteDimensional (ZMod 3) V] [Finite P],
      Module.finrank (ZMod 3) V = n → ∀ C : Set P, IsGreedyCapset C → Nat.card C = 2 ^ n
  | 0, V, P, _, _, _, _, _, hn, C, hGC => by
    have hCin : C = Set.univ := (isGreedyCapset_of_finrank_eq_zero hn).mp hGC
    subst hCin
    have htop : Nat.card (⊤ : AffineSubspace (ZMod 3) P) =
        Nat.card (ZMod 3) ^ Module.finrank (ZMod 3) (⊤ : AffineSubspace (ZMod 3) P).direction :=
      natCard_eq_pow_finrank_direction ⟨Classical.arbitrary P, mem_top (ZMod 3) V _⟩
    have hEq1 : Nat.card (Set.univ : Set P) = Nat.card P := Nat.card_congr (Equiv.Set.univ P)
    have hEq2 : Nat.card P = Nat.card (⊤ : AffineSubspace (ZMod 3) P) :=
      Nat.card_congr (Equiv.Set.univ P).symm
    rw [hEq1, hEq2, htop, direction_top, finrank_top, hn, pow_zero, pow_zero]
  | m + 1, V, P, _, _, _, _, _, hn, C, hGC => by
    classical
    obtain ⟨H₀, H₁, H₂, hH₀, hH₁, hH₂, h01, h02, hne01, hne02, hne12, hdisj, hG1, hG2⟩ :=
      (isGreedyCapset_iff_exists_hyperplane hn C).mp hGC
    obtain ⟨_, _, hd12, huniv⟩ :=
      parallel_hyperplane_trichotomy hH₀ hH₁ hH₂ h01 h02 hne01 hne02 hne12
    let _ : Nonempty H₁ := hH₁.nonempty.to_subtype
    let _ : Nonempty H₂ := hH₂.nonempty.to_subtype
    have : FiniteDimensional (ZMod 3) H₁.direction :=
      Submodule.finiteDimensional_of_le (le_top : H₁.direction ≤ ⊤)
    have : FiniteDimensional (ZMod 3) H₂.direction :=
      Submodule.finiteDimensional_of_le (le_top : H₂.direction ≤ ⊤)
    obtain ⟨_, hfin1⟩ := (isHyperplane_iff_finrank_direction_add_one_eq H₁).mp hH₁
    obtain ⟨_, hfin2⟩ := (isHyperplane_iff_finrank_direction_add_one_eq H₂).mp hH₂
    have hcard1 : Nat.card (Subtype.val ⁻¹' C : Set H₁) = 2 ^ m :=
      natCard_greedyCapset_aux m (by omega) (Subtype.val ⁻¹' C : Set H₁) hG1
    have hcard2 : Nat.card (Subtype.val ⁻¹' C : Set H₂) = 2 ^ m :=
      natCard_greedyCapset_aux m (by omega) (Subtype.val ⁻¹' C : Set H₂) hG2
    have hequiv : C ≃ (Subtype.val ⁻¹' C : Set H₁) ⊕ (Subtype.val ⁻¹' C : Set H₂) :=
      { toFun := fun ⟨x, hx⟩ ↦
          have hxuniv : x ∈ (H₀ : Set P) ∪ H₁ ∪ H₂ := huniv.symm ▸ Set.mem_univ x
          if h1 : x ∈ H₁ then Sum.inl ⟨⟨x, h1⟩, hx⟩
          else if h2 : x ∈ H₂ then Sum.inr ⟨⟨x, h2⟩, hx⟩
          else False.elim (by
            rcases hxuniv with (h0 | h1') | h2'
            · exact Set.disjoint_left.mp hdisj hx h0
            · exact h1 h1'
            · exact h2 h2')
        invFun := fun
          | Sum.inl ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
          | Sum.inr ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          dsimp only
          split_ifs with h1 h2
          · rfl
          · rfl
          · exfalso
            have hxuniv : x ∈ (H₀ : Set P) ∪ H₁ ∪ H₂ := huniv.symm ▸ Set.mem_univ x
            rcases hxuniv with (h0 | h1') | h2'
            · exact Set.disjoint_left.mp hdisj hx h0
            · exact h1 h1'
            · exact h2 h2'
        right_inv := by
          rintro (⟨⟨x, hx1⟩, hx⟩ | ⟨⟨x, hx2⟩, hx⟩)
          · dsimp only
            split_ifs
            rfl
          · dsimp only
            split_ifs with h1
            · exact absurd hx2 (Set.disjoint_left.mp hd12 h1)
            · rfl }
    rw [Nat.card_congr hequiv, Nat.card_sum, hcard1, hcard2, pow_succ, mul_two]

/-- Every greedy capset in an `n`-dimensional affine space over `ZMod 3` has cardinality `2 ^ n`. -/
theorem IsGreedyCapset.natCard_eq [FiniteDimensional (ZMod 3) V] [Finite P]
    {C : Set P} (hC : IsGreedyCapset C) :
    Nat.card C = 2 ^ Module.finrank (ZMod 3) V :=
  natCard_greedyCapset_aux (Module.finrank (ZMod 3) V) rfl C hC

/-- **Theorem**: In any finite-dimensional affine space `P` over `ZMod 3`,
`C` is a greedy capset if and only if it has the recursive hyperplane-removal structure
`HasGreedyStructure C`, and in particular `Nat.card C = 2 ^ Module.finrank (ZMod 3) V`. -/
theorem main_theorem [FiniteDimensional (ZMod 3) V] [Finite P] (C : Set P) :
    (IsGreedyCapset C ↔ HasGreedyStructure C) ∧
      (IsGreedyCapset C → Nat.card C = 2 ^ Module.finrank (ZMod 3) V) :=
  ⟨isGreedyCapset_iff_hasGreedyStructure C, fun hC ↦ hC.natCard_eq⟩

/-- **Theorem in `Fin n → ZMod 3`**: `C` is a greedy capset if and only if
`HasGreedyStructure C`, and in particular `Nat.card C = 2 ^ n`. -/
theorem main_theorem_fin (n : ℕ) (C : Set (Fin n → ZMod 3)) :
    (IsGreedyCapset C ↔ HasGreedyStructure C) ∧ (IsGreedyCapset C → Nat.card C = 2 ^ n) :=
  ⟨isGreedyCapset_iff_hasGreedyStructure C, fun hC ↦ by
    simpa [Module.finrank_fin_fun] using hC.natCard_eq⟩

/-- **Theorem, Hyperplane Characterization in `Fin (n + 1) → ZMod 3`**:
`C ⊆ Fin (n + 1) → ZMod 3` is a greedy capset if and only if there is a hyperplane `H₀` disjoint
from `C` such that `Subtype.val ⁻¹' C` is a greedy capset in `H₁` and `H₂`. -/
theorem isGreedyCapset_fin_succ_iff (n : ℕ) (C : Set (Fin (n + 1) → ZMod 3)) :
    IsGreedyCapset C ↔
      ∃ (H₀ H₁ H₂ : AffineSubspace (ZMod 3) (Fin (n + 1) → ZMod 3))
        (_ : H₀.IsHyperplane) (hH₁ : H₁.IsHyperplane) (hH₂ : H₂.IsHyperplane),
        H₀ ∥ H₁ ∧ H₀ ∥ H₂ ∧ H₀ ≠ H₁ ∧ H₀ ≠ H₂ ∧ H₁ ≠ H₂ ∧
        Disjoint C H₀ ∧
        (let _ : Nonempty H₁ := hH₁.nonempty.to_subtype
         IsGreedyCapset (Subtype.val ⁻¹' C : Set H₁)) ∧
        (let _ : Nonempty H₂ := hH₂.nonempty.to_subtype
         IsGreedyCapset (Subtype.val ⁻¹' C : Set H₂)) :=
  isGreedyCapset_iff_exists_hyperplane (Module.finrank_fin_fun (ZMod 3) (n := n + 1)) C

/-- Every finite greedy capset `C : Finset (Fin n → ZMod 3)` has cardinality `C.card = 2 ^ n`. -/
theorem IsGreedyCapset.finset_card_eq {n : ℕ} {C : Finset (Fin n → ZMod 3)}
    (hC : IsGreedyCapset (C : Set (Fin n → ZMod 3))) :
    C.card = 2 ^ n := by
  have hnat : Nat.card (C : Set (Fin n → ZMod 3)) = 2 ^ n := (main_theorem_fin n C).2 hC
  simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using hnat

/-- Every finite greedy capset `C : Finset (Fin n → ZMod 3)` satisfies `C.IsCapSet`. -/
theorem IsGreedyCapset.finsetIsCapSet {n : ℕ} {C : Finset (Fin n → ZMod 3)}
    (hC : IsGreedyCapset (C : Set (Fin n → ZMod 3))) :
    C.IsCapSet :=
  (isCapset_coe_iff_finsetIsCapSet C).mp hC.isCapset

/-- **Non-uniqueness of Greedy Capsets**: in `Fin 1 → ZMod 3`, there exist two distinct greedy
capsets. -/
theorem exists_ne_isGreedyCapset_fin_one :
    ∃ C₁ C₂ : Set (Fin 1 → ZMod 3), IsGreedyCapset C₁ ∧ IsGreedyCapset C₂ ∧ C₁ ≠ C₂ := by
  have hdim : Module.finrank (ZMod 3) (Fin 1 → ZMod 3) = 1 :=
    Module.finrank_fin_fun (ZMod 3) (n := 1)
  refine ⟨Set.univ \ {fun _ ↦ 2}, Set.univ \ {fun _ ↦ 0},
    (isGreedyCapset_of_finrank_eq_one hdim).mpr ⟨fun _ ↦ 2, rfl⟩,
    (isGreedyCapset_of_finrank_eq_one hdim).mpr ⟨fun _ ↦ 0, rfl⟩, fun hEq ↦ ?_⟩
  have hmem : (0 : Fin 1 → ZMod 3) ∈ (Set.univ \ {fun _ ↦ (2 : ZMod 3)}) := by
    refine ⟨Set.mem_univ _, fun h ↦ ?_⟩
    exact absurd (congr_fun h 0) (by decide)
  rw [hEq] at hmem
  exact hmem.2 rfl

end MainCharacterization

end Papers.arxiv_2502_06005
