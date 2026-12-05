module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Molnár, "Notes on ultrafilter
   extensions of almost bounded structures", arXiv:2502.09451, https://arxiv.org/abs/2502.09451.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.IndependentFamily
public import Papers.arxiv_2502_09451.ComponentCounting
public import Papers.arxiv_2502_09451.Saturation

import Mathlib.Tactic.FinCases

/-!
# Neighborhood Cardinalities in Ultrafilter Extensions (Example 2.16 and Proposition 2.17)

Formalization of Example 2.16 and Proposition 2.17 from
Section 2.5 of Zalán Molnár, *"Notes on ultrafilter extensions of almost bounded structures"*
(`arXiv:2502.09451`):
1. `ex2Rel` and `example_ex2` (Example 2.16): on $A \uplus B$ with $|A| = \aleph_0 < |B|$ and
   $R = \mathrm{id}_A$, $\mathcal{A}^{\mathrm{ue}}$ has $2^{2^{\aleph_0}}$ reflexive points while
   any regular ultrapower $\mathcal{A}^*$ of cardinality $|\mathrm{Uf}(A \uplus B)|$ has at least
   $2^{2^{|B|}}$ reflexive points, obstructing $\mathcal{A}^{\mathrm{ue}} \cong \mathcal{A}^*$
   whenever $2^{2^{\aleph_0}} < 2^{2^{|B|}}$ (in particular whenever $2^{2^{\aleph_0}} \le |B|$).
   Conversely (`example_ex2_nonempty_equiv_of_two_pow_two_pow_eq`,
   `example_ex2_nonempty_equiv_of_two_pow_eq`, `example_ex2_forall_isEmpty_equiv_iff`), whenever
   $2^{2^{|B|}} = 2^{2^{\aleph_0}}$ (e.g. when $2^{|B|} = 2^{\aleph_0}$), any regular ultrapower
   over an index set of cardinality $2^{\aleph_0}$ satisfies
   $|\mathcal{A}^*| = |\mathrm{Uf}(A \uplus B)|$ and
   $\mathcal{A}^{\mathrm{ue}} \cong \mathcal{A}^*$, so $2^{2^{\aleph_0}} < 2^{2^{|B|}}$ is
   necessary and sufficient under standard Lean axioms.
2. `ballIsoWitnesses`, `pOmegaIsoClass`, `prop_3_4_6`, and `prop_3_4_6_iInf` (Proposition 2.17):
   for an almost bounded structure $\mathcal{A}$ and $u \in \mathrm{Uf}(A)$, if the sets
   $V_n = \{w \in A : \langle w \rangle_S^n \cong_P \langle u \rangle_{S^{\mathrm{ue}}}^n\}$ are
   all infinite, then the $\cong_P$-isomorphism class
   $\{v \in \mathrm{Uf}(A) : \langle u \rangle_{S^{\mathrm{ue}}}^\omega \cong_P
   \langle v \rangle_{S^{\mathrm{ue}}}^\omega\}$ has cardinality
   $2^{2^{\lambda_m}} = 2^{2^{\inf_{n \in \omega} |V_n|}}$, constructed via Hausdorff's independent
   family theorem (`Set.exists_isIndependentFamily_card_two_pow`) along an infinite descending chain
   of witness subsets.

## Formalization Notes

In `main.tex` (Example 2.16, lines 908–912), the author assumes
only $|A| = \aleph_0 < |B|$ and concludes $\mathcal{A}^{\mathrm{ue}} \not\cong \mathcal{A}^*$ by
comparing $2^{2^{|B|}}$ and $2^{2^{\aleph_0}}$. Under standard Lean axioms, $\aleph_0 < |B|$ alone
implies only $2^{2^{\aleph_0}} \le 2^{2^{|B|}}$; if $2^{2^{|B|}} = 2^{2^{\aleph_0}}$ (for instance
$|B| = \aleph_1$ with $2^{\aleph_1} = 2^{\aleph_0}$), Theorem 2.14 and Chang–Keisler uniqueness
actually yield $\mathcal{A}^{\mathrm{ue}} \cong \mathcal{A}^*$ for every regular ultrapower with
$|I| = 2^{\aleph_0}$ (`example_ex2_nonempty_equiv_of_two_pow_eq`,
`example_ex2_forall_isEmpty_equiv_iff`). See `README.md#formalization-notes`.
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Molnár, "Notes on ultrafilter
   extensions of almost bounded structures", arXiv:2502.09451, https://arxiv.org/abs/2502.09451.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2502_09451/README.md.
-/

@[expose] public section

namespace Papers.arxiv_2502_09451

universe u v

open Cardinal Filter FirstOrder FirstOrder.Language SetRel

/-! ### Example 2.16 (`ex:2`) -/

section Example216

/-- The diagonal relation $\mathrm{id}_A$ on $A \oplus B$ from Example 2.16. -/
def ex2Rel (A : Type u) (B : Type v) : SetRel (A ⊕ B) (A ⊕ B) :=
  {p | ∃ a : A, p = (Sum.inl a, Sum.inl a)}

/-- Definitional expansion of `ex2Rel`. -/
theorem ex2Rel_def (A : Type u) (B : Type v) :
    ex2Rel A B = {p | ∃ a : A, p = (Sum.inl a, Sum.inl a)} := rfl

/-- Membership characterization for `ex2Rel`. -/
@[simp, grind =]
theorem mem_ex2Rel_iff {A : Type u} {B : Type v} {x y : A ⊕ B} :
    (x, y) ∈ ex2Rel A B ↔ ∃ a : A, x = Sum.inl a ∧ y = Sum.inl a := by
  simp [ex2Rel_def]

/-- `ex2Rel A B` has bounded degree at most `1`. -/
theorem ex2Rel_isBoundedWith (A : Type u) (B : Type v) :
    IsBoundedWith (ex2Rel A B) 1 := by
  intro w
  cases w with
  | inl a =>
    have hpred : (ex2Rel A B).pred {Sum.inl a} = {Sum.inl a} := by
      ext z
      simp only [SetRel.mem_pred_iff, Set.mem_singleton_iff, mem_ex2Rel_iff]
      constructor
      · rintro ⟨_, rfl, b, h1, h2⟩
        obtain rfl := Sum.inl.inj h2
        exact h1
      · rintro rfl; exact ⟨Sum.inl a, rfl, a, rfl, rfl⟩
    have hsucc : (ex2Rel A B).succ (Sum.inl a) = {Sum.inl a} := by
      ext z
      simp only [SetRel.mem_succ_iff, Set.mem_singleton_iff, mem_ex2Rel_iff]
      constructor
      · rintro ⟨b, h1, h2⟩
        obtain rfl := Sum.inl.inj h1
        exact h2
      · rintro rfl; exact ⟨a, rfl, rfl⟩
    rw [hpred, hsucc]
    exact ⟨Set.finite_singleton _, by simp, Set.finite_singleton _, by simp⟩
  | inr b =>
    have hpred : (ex2Rel A B).pred {Sum.inr b} = ∅ := by
      ext z
      simp [SetRel.mem_pred_iff, mem_ex2Rel_iff]
    have hsucc : (ex2Rel A B).succ (Sum.inr b) = ∅ := by
      ext z
      simp [SetRel.mem_succ_iff, mem_ex2Rel_iff]
    rw [hpred, hsucc]
    exact ⟨Set.finite_empty, by simp, Set.finite_empty, by simp⟩

/-- `ex2Rel A B` is almost bounded with bound `1`. -/
theorem ex2Rel_isAlmostBoundedWith (A : Type u) (B : Type v) :
    IsAlmostBoundedWith (ex2Rel A B) 1 :=
  (ex2Rel_isBoundedWith A B).isAlmostBoundedWith

/-- `ex2Rel A B` has no infinite-degree nodes. -/
theorem ex2Rel_infDegreeNodes_eq_empty (A : Type u) (B : Type v) :
    infDegreeNodes (ex2Rel A B) = ∅ := by
  ext w
  simp only [mem_infDegreeNodes_iff, hasInfiniteDegree_iff, Set.mem_empty_iff_false, iff_false,
    not_or, Set.not_infinite]
  exact ⟨((ex2Rel_isBoundedWith A B) w).1, ((ex2Rel_isBoundedWith A B) w).2.2.1⟩

private lemma card_refl_ue_ex2Rel {A B : Type u} (hA : #A = ℵ₀) :
    #({u : Ultrafilter (A ⊕ B) | (u, u) ∈ (ex2Rel A B).ultrafilterExtension}) =
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) := by
  have hdiag_eq : {w : A ⊕ B | (w, w) ∈ ex2Rel A B} = Set.range (Sum.inl : A → A ⊕ B) := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_ex2Rel_iff, and_self, Set.mem_range]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
  have hrefl_iff : ∀ u : Ultrafilter (A ⊕ B),
      (u, u) ∈ (ex2Rel A B).ultrafilterExtension ↔ Set.range (Sum.inl : A → A ⊕ B) ∈ u := by
    intro u
    rw [observation_ue_refl_iff (ex2Rel_isBoundedWith A B).isBounded.isAlmostBounded u, hdiag_eq]
  let ReflSet := {u : Ultrafilter (A ⊕ B) | (u, u) ∈ (ex2Rel A B).ultrafilterExtension}
  let toRefl : Ultrafilter A → ReflSet := fun uA ↦
    ⟨Ultrafilter.map Sum.inl uA, (hrefl_iff _).mpr (by
      rw [Ultrafilter.mem_map]
      have huniv : (Sum.inl ⁻¹' Set.range (Sum.inl : A → A ⊕ B) : Set A) = Set.univ := by
        ext a; simp
      rw [huniv]; exact Filter.univ_mem)⟩
  let fromRefl : ReflSet → Ultrafilter A := fun u ↦
    u.1.comap Sum.inl_injective ((hrefl_iff u.1).mp u.2)
  have hleft : Function.LeftInverse fromRefl toRefl := fun uA ↦ by
    apply Ultrafilter.ext
    intro S
    change S ∈ (Ultrafilter.map Sum.inl uA).comap Sum.inl_injective _ ↔ S ∈ uA
    rw [Ultrafilter.mem_comap, Ultrafilter.mem_map, Set.preimage_image_eq _ Sum.inl_injective]
  have hright : Function.RightInverse fromRefl toRefl := fun u ↦ by
    apply Subtype.ext
    apply Ultrafilter.ext
    intro T
    change T ∈ Ultrafilter.map Sum.inl (u.1.comap Sum.inl_injective _) ↔ T ∈ u.1
    rw [Ultrafilter.mem_map, Ultrafilter.mem_comap]
    have hrange : Set.range (Sum.inl : A → A ⊕ B) ∈ u.1 := (hrefl_iff u.1).mp u.2
    constructor
    · intro hT
      refine Filter.mem_of_superset hT ?_
      rintro _ ⟨a, ha, rfl⟩
      exact ha
    · intro hT
      refine Filter.mem_of_superset (Filter.inter_mem hT hrange) ?_
      rintro w ⟨hwT, a, rfl⟩
      exact ⟨a, hwT, rfl⟩
  have hmk : #ReflSet = #(Ultrafilter A) :=
    (Cardinal.mk_congr (Equiv.mk toRefl fromRefl hleft hright)).symm
  have _ : Infinite A := Cardinal.infinite_iff.mpr (by rw [hA])
  rw [hmk, Cardinal.mk_ultrafilter_of_infinite, hA]

private lemma le_card_refl_ultrapower_ex2Rel {A B I : Type u}
    (hA : #A = ℵ₀) (hB : ℵ₀ < #B) {D : Ultrafilter I}
    (hD : IsRegularUltrafilter D #I)
    (hcard_eq : #(Language.Ultrapower D (A ⊕ B)) = #(Ultrafilter (A ⊕ B))) :
    (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #B) ≤
      #({x : Language.Ultrapower D (A ⊕ B) |
        (x, x) ∈ ultrapowerRel (ex2Rel A B) D}) := by
  classical
  have hAB_card : #(A ⊕ B) = #B := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, hA]
    exact Cardinal.add_eq_right (le_of_lt hB) (le_of_lt hB)
  have _ : Infinite (A ⊕ B) := Cardinal.infinite_iff.mpr (by rw [hAB_card]; exact le_of_lt hB)
  have huf_card : #(Ultrafilter (A ⊕ B)) = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #B) := by
    rw [Cardinal.mk_ultrafilter_of_infinite, hAB_card]
  have hup_le : #(Language.Ultrapower D (A ⊕ B)) ≤ (2 : Cardinal.{u}) ^ (#B * #I) := by
    calc #(Language.Ultrapower D (A ⊕ B))
        ≤ #(I → A ⊕ B) := Cardinal.mk_quotient_le
      _ = #(A ⊕ B) ^ #I := by simp
      _ = (#B) ^ #I := by rw [hAB_card]
      _ ≤ ((2 : Cardinal.{u}) ^ #B) ^ #I :=
          Cardinal.power_le_power_right (le_of_lt (Cardinal.cantor #B))
      _ = (2 : Cardinal.{u}) ^ (#B * #I) := Cardinal.power_mul.symm
  have h0_lt_B : (0 : Cardinal.{u}) < #B :=
    lt_trans (Cardinal.aleph0_pos : (0 : Cardinal.{u}) < (ℵ₀ : Cardinal.{u})) hB
  obtain ⟨i_init, _⟩ := Ultrafilter.nonempty_of_mem (Filter.univ_mem : Set.univ ∈ D)
  have _ : Nonempty I := ⟨i_init⟩
  have hI_ne : #I ≠ 0 := Cardinal.mk_ne_zero I
  have hBI_lt : #B < #I := by
    by_contra hle
    push Not at hle
    have hmul : #B * #I = #B := Cardinal.mul_eq_left (le_of_lt hB) hle hI_ne
    rw [hcard_eq, huf_card, hmul] at hup_le
    exact not_lt_of_ge hup_le (Cardinal.cantor ((2 : Cardinal.{u}) ^ #B))
  have hI_inf : ℵ₀ ≤ #I := le_of_lt (lt_trans hB hBI_lt)
  have hmul_I : #B * #I = #I :=
    Cardinal.mul_eq_right hI_inf (le_of_lt hBI_lt) (ne_of_gt h0_lt_B : #B ≠ 0)
  have hpow_le_I : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #B) ≤ (2 : Cardinal.{u}) ^ #I := by
    rw [← huf_card, ← hcard_eq, ← hmul_I]
    exact hup_le
  have _ : Infinite A := Cardinal.infinite_iff.mpr (by rw [hA])
  let aSeq : ℕ → A := Infinite.natEmbedding A
  have haSeq_inj : Function.Injective aSeq := (Infinite.natEmbedding A).injective
  obtain ⟨I', hI'_anti, hI'_mem, hI'_inter⟩ := hD.isAlephOneIncomplete hI_inf
  have hI'_anti_le : ∀ {m n : ℕ}, m ≤ n → I' n ⊆ I' m := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hI'_anti k).trans ih
  have hex_max : ∀ i : I, i ∈ I' 0 → ∃ n : ℕ, i ∈ I' n ∧ i ∉ I' (n + 1) := by
    intro i hi0
    by_contra hnot
    push Not at hnot
    have hall : ∀ n : ℕ, i ∈ I' n := Nat.rec hi0 hnot
    have hi_inter : i ∈ ⋂ n : ℕ, I' n := Set.mem_iInter.mpr hall
    rw [hI'_inter] at hi_inter
    exact hi_inter
  let f : I → A ⊕ B := fun i ↦
    if h0 : i ∈ I' 0 then Sum.inl (aSeq (Classical.choose (hex_max i h0))) else Sum.inl (aSeq 0)
  let x₀ : Language.Ultrapower D (A ⊕ B) := (f : Language.Ultrapower D (A ⊕ B))
  have hx₀_refl : (x₀, x₀) ∈ ultrapowerRel (ex2Rel A B) D := by
    change ((f : Language.Ultrapower D (A ⊕ B)), (f : Language.Ultrapower D (A ⊕ B))) ∈
      ultrapowerRel (ex2Rel A B) D
    rw [mem_ultrapowerRel_iff]
    refine Filter.mem_of_superset Filter.univ_mem fun i _ ↦ ?_
    dsimp [f]
    split_ifs <;> simp
  have hx₀_nondiag : ∀ c : A ⊕ B, x₀ ≠ Language.Ultrapower.const D c := by
    intro c heq
    have hconst : {i : I | f i = c} ∈ D := Quotient.exact' heq
    obtain ⟨i₀, hi₀_eq, hi₀_0⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hconst (hI'_mem 0))
    let n₀ := Classical.choose (hex_max i₀ hi₀_0)
    have hc_eq : c = Sum.inl (aSeq n₀) := by
      rw [← hi₀_eq]; dsimp [f]; rw [dite_eq_left hi₀_0]
    obtain ⟨i₁, hi₁_eq, hi₁_succ⟩ :=
      Ultrafilter.nonempty_of_mem (Filter.inter_mem hconst (hI'_mem (n₀ + 1)))
    have hi₁_0 : i₁ ∈ I' 0 := hI'_anti_le (Nat.zero_le (n₀ + 1)) hi₁_succ
    have hle_n : n₀ + 1 ≤ Classical.choose (hex_max i₁ hi₁_0) := by
      by_contra hlt
      push Not at hlt
      exact (Classical.choose_spec (hex_max i₁ hi₁_0)).2 (hI'_anti_le hlt hi₁_succ)
    have hfi₁ : f i₁ = Sum.inl (aSeq (Classical.choose (hex_max i₁ hi₁_0))) := by
      dsimp [f]; rw [dite_eq_left hi₁_0]
    rw [hi₁_eq, hc_eq] at hfi₁
    have hidx_eq : Classical.choose (hex_max i₁ hi₁_0) = n₀ :=
      haSeq_inj (Sum.inl.inj hfi₁.symm)
    omega
  let R := ex2Rel A B
  have hR_ab : IsAlmostBoundedWith R 1 := ex2Rel_isAlmostBoundedWith A B
  have _ : Finite (infDegreeNodes R) := hR_ab.1.to_subtype
  have hS_eq : boundedPart R = R := by
    ext p
    rcases p with ⟨x, y⟩
    simp only [mem_boundedPart_iff, notMem_infDegreeNodes_iff, and_iff_left_iff_imp]
    intro _
    exact ⟨⟨((ex2Rel_isBoundedWith A B) x).1, ((ex2Rel_isBoundedWith A B) x).2.2.1⟩,
      ⟨((ex2Rel_isBoundedWith A B) y).1, ((ex2Rel_isBoundedWith A B) y).2.2.1⟩⟩
  have h26 := lemma_26_iii hR_ab hI_inf hD x₀ hx₀_nondiag
  let Cand := {S : Set (Language.Ultrapower D (A ⊕ B)) |
    ∃ y : Language.Ultrapower D (A ⊕ B),
      (∀ a : A ⊕ B, y ≠ Language.Ultrapower.const D a) ∧
      Nonempty (PointedPOmegaIso
        (ultrapowerRel (boundedPart R) D) (ultrapowerRel (infEdges R) D)
        (fun t : infDegreeNodes R ↦ Language.Ultrapower.const D t.1)
        (ultrapowerRel (boundedPart R) D) (ultrapowerRel (infEdges R) D)
        (fun t : infDegreeNodes R ↦ Language.Ultrapower.const D t.1) y x₀) ∧
      reachOmega (ultrapowerRel (boundedPart R) D) y = S}
  let ReflUp := {x : Language.Ultrapower D (A ⊕ B) | (x, x) ∈ ultrapowerRel R D}
  let witness : Cand → ReflUp := fun S ↦
    ⟨Classical.choose S.2, by
      obtain ⟨_, ⟨η⟩, _⟩ := Classical.choose_spec S.2
      have hroot := η.map_rel_iff
        ⟨Classical.choose S.2, mem_reachOmega_self _ (Classical.choose S.2)⟩
        ⟨Classical.choose S.2, mem_reachOmega_self _ (Classical.choose S.2)⟩
      rw [η.apply_root] at hroot
      have hmem := hroot.mp (by simpa [hS_eq] using hx₀_refl)
      simpa [ReflUp, hS_eq] using hmem⟩
  have hwitness_inj : Function.Injective witness := by
    intro S₁ S₂ h
    have hy_eq : Classical.choose S₁.2 = Classical.choose S₂.2 := congrArg Subtype.val h
    obtain ⟨_, _, hS₁⟩ := Classical.choose_spec S₁.2
    obtain ⟨_, _, hS₂⟩ := Classical.choose_spec S₂.2
    apply Subtype.ext
    rw [← hS₁, ← hS₂, hy_eq]
  have hcand_le : Cardinal.lift.{u} #Cand ≤ Cardinal.lift.{u} #ReflUp :=
    Cardinal.lift_le.{u}.mpr (Cardinal.mk_le_of_injective hwitness_inj)
  have htrans := h26.trans hcand_le
  rw [Cardinal.lift_id] at htrans
  exact hpow_le_I.trans htrans

/-- Example 2.16 (`ex:2`): for `R = id_A` on `A ⊕ B` with `#A = ℵ₀ < #B` and a regular ultrafilter
`D` on `I` satisfying `#(Language.Ultrapower D (A ⊕ B)) = #(Ultrafilter (A ⊕ B))`, the ultrafilter
extension has `2 ^ (2 ^ ℵ₀)` reflexive points while the ultrapower has at least `2 ^ (2 ^ #B)`
reflexive points, so the two structures cannot be isomorphic whenever
`2 ^ (2 ^ ℵ₀) < 2 ^ (2 ^ #B)`. -/
theorem example_ex2 {A B I : Type u} (hA : #A = ℵ₀) (hB : ℵ₀ < #B)
    {D : Ultrafilter I} (hD : IsRegularUltrafilter D #I)
    (hcard_eq : #(Language.Ultrapower D (A ⊕ B)) = #(Ultrafilter (A ⊕ B))) :
    #({u : Ultrafilter (A ⊕ B) | (u, u) ∈ (ex2Rel A B).ultrafilterExtension}) =
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) ∧
    (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #B) ≤
      #({x : Language.Ultrapower D (A ⊕ B) |
        (x, x) ∈ ultrapowerRel (ex2Rel A B) D}) ∧
    ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) <
        (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #B) →
      IsEmpty (@Language.Equiv Language.graph (Ultrafilter (A ⊕ B))
        (Language.Ultrapower D (A ⊕ B))
        (ex2Rel A B).ultrafilterExtension.toGraphStructure
        (ultrapowerRel (ex2Rel A B) D).toGraphStructure)) := by
  have h1 : #({u : Ultrafilter (A ⊕ B) | (u, u) ∈ (ex2Rel A B).ultrafilterExtension}) =
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) :=
    card_refl_ue_ex2Rel (B := B) hA
  have h2 := le_card_refl_ultrapower_ex2Rel hA hB hD hcard_eq
  refine ⟨h1, h2, fun hlt ↦ ⟨fun e ↦ ?_⟩⟩
  let _ : Language.graph.Structure (Ultrafilter (A ⊕ B)) :=
    (ex2Rel A B).ultrafilterExtension.toGraphStructure
  let _ : Language.graph.Structure (Language.Ultrapower D (A ⊕ B)) :=
    (ultrapowerRel (ex2Rel A B) D).toGraphStructure
  let ReflUe := {u : Ultrafilter (A ⊕ B) | (u, u) ∈ (ex2Rel A B).ultrafilterExtension}
  let ReflUp := {x : Language.Ultrapower D (A ⊕ B) | (x, x) ∈ ultrapowerRel (ex2Rel A B) D}
  have he_refl : ∀ u : Ultrafilter (A ⊕ B),
      (u, u) ∈ (ex2Rel A B).ultrafilterExtension ↔
        (e u, e u) ∈ ultrapowerRel (ex2Rel A B) D := by
    intro u
    have hrel := e.map_rel Language.graphRel.adj ![u, u]
    have hcomp : (e ∘ ![u, u]) = ![e u, e u] := by
      ext j; fin_cases j <;> rfl
    rw [hcomp] at hrel
    exact hrel.symm
  let eqRefl : ReflUe ≃ ReflUp :=
    { toFun := fun u ↦ ⟨e u.1, (he_refl u.1).mp u.2⟩
      invFun := fun x ↦ ⟨e.symm x.1, by
        change (e.symm x.1, e.symm x.1) ∈ (ex2Rel A B).ultrafilterExtension
        rw [he_refl, e.apply_symm_apply]
        exact x.2⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1) }
  have hcard_refl_eq : #ReflUe = #ReflUp := Cardinal.mk_congr eqRefl
  have h1' : #ReflUe = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) := h1
  rw [← h1', hcard_refl_eq] at hlt
  exact not_lt_of_ge h2 hlt

/-- Unconditional specialization of Example 2.16 under standard Lean axioms when
`(2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) ≤ #B`. -/
theorem example_ex2_isEmpty_equiv_of_le {A B I : Type u} (hA : #A = ℵ₀)
    (hB_large : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) ≤ #B)
    {D : Ultrafilter I} (hD : IsRegularUltrafilter D #I)
    (hcard_eq : #(Language.Ultrapower D (A ⊕ B)) = #(Ultrafilter (A ⊕ B))) :
    IsEmpty (@Language.Equiv Language.graph (Ultrafilter (A ⊕ B))
      (Language.Ultrapower D (A ⊕ B))
      (ex2Rel A B).ultrafilterExtension.toGraphStructure
      (ultrapowerRel (ex2Rel A B) D).toGraphStructure) := by
  have hlt1 : ℵ₀ < (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) :=
    lt_trans (Cardinal.cantor ℵ₀) (Cardinal.cantor ((2 : Cardinal.{u}) ^ ℵ₀))
  have hB : ℵ₀ < #B := lt_of_lt_of_le hlt1 hB_large
  have hlt2 : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) <
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #B) :=
    lt_of_le_of_lt hB_large
      (lt_trans (Cardinal.cantor #B) (Cardinal.cantor ((2 : Cardinal.{u}) ^ #B)))
  exact (example_ex2 hA hB hD hcard_eq).2.2 hlt2

private lemma exists_isRegularUltrafilter_mk_eq {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ (I : Type u) (D : Ultrafilter I), #I = κ ∧ IsRegularUltrafilter D #I := by
  classical
  have _ : Infinite κ.out := Cardinal.infinite_iff.mpr (by rwa [Cardinal.mk_out])
  let I : Type u := Finset κ.out
  have hI : #I = κ := (Cardinal.mk_finset_of_infinite κ.out).trans (Cardinal.mk_out κ)
  let F : κ.out → Set I := fun α ↦ {s : I | α ∈ s}
  have hfip : Ultrafilter.HasFiniteIntersectionProperty (Set.range F) := by
    intro G hG_sub
    choose g hg using fun x : G ↦ hG_sub x.2
    let s₀ : I := Finset.univ.image g
    refine ⟨s₀, Set.mem_iInter₂.mpr fun Y hY ↦ ?_⟩
    have hmem_s₀ : s₀ ∈ F (g ⟨Y, hY⟩) := Finset.mem_image_of_mem g (Finset.mem_univ _)
    rwa [hg ⟨Y, hY⟩] at hmem_s₀
  obtain ⟨D, hD⟩ := hfip.exists_ultrafilter
  have hreg : IsRegularUltrafilter D κ :=
    ⟨F, fun α ↦ hD (A := F α) ⟨α, rfl⟩, fun s ↦ s.finite_toSet⟩
  exact ⟨I, D, hI, hI.symm ▸ hreg⟩

private lemma ex2_elementaryEquivalent_ue_ultrapower (A B : Type u) {I : Type u}
    (D : Ultrafilter I) :
    @FirstOrder.Language.ElementarilyEquivalent Language.graph
      (Ultrafilter (A ⊕ B)) (Language.Ultrapower.{u, u} D (A ⊕ B))
      (ex2Rel A B).ultrafilterExtension.toGraphStructure
      (ultrapowerRel (ex2Rel A B) D).toGraphStructure := by
  let R := ex2Rel A B
  have hR : IsAlmostBoundedWith R 1 := ex2Rel_isAlmostBoundedWith A B
  have _ : Finite (infDegreeNodes R) := hR.1.to_subtype
  let _ : Language.graph.Structure (A ⊕ B) := R.toGraphStructure
  let _ : Language.graph.Structure (Ultrafilter (A ⊕ B)) := R.ultrafilterExtension.toGraphStructure
  let _ : Language.graph.Structure (Language.Ultrapower.{u, u} D (A ⊕ B)) :=
    (ultrapowerRel R D).toGraphStructure
  obtain ⟨I₀, D₀, hD₀⟩ := exists_isRegularUltrafilter ((2 : Cardinal.{u}) ^ #(A ⊕ B))
  obtain ⟨⟨f_ue, _⟩, _⟩ := thm_almost_bounded hR hD₀
  have hstr : (ultrapowerRel R D).toGraphStructure =
      (FirstOrder.Language.Ultraproduct.structure :
        Language.graph.Structure ((D : Filter I).Product (fun _ ↦ A ⊕ B))) := by
    ext n fn x
    · exact isEmptyElim fn
    · match n, fn with
      | 2, .adj =>
        obtain ⟨a₀, ha₀⟩ := Quotient.exists_rep (x 0)
        obtain ⟨a₁, ha₁⟩ := Quotient.exists_rep (x 1)
        have hvec : x = fun j : Fin 2 ↦
            ((![a₀, a₁] j : I → A ⊕ B) : Language.Ultrapower D (A ⊕ B)) := by
          ext j
          fin_cases j
          · exact ha₀.symm
          · exact ha₁.symm
        rw [hvec]
        change ((a₀ : Language.Ultrapower D (A ⊕ B)), (a₁ : Language.Ultrapower D (A ⊕ B))) ∈
            ultrapowerRel R D ↔ {i : I | (a₀ i, a₁ i) ∈ R} ∈ (D : Filter I)
        rfl
  let f_star : (A ⊕ B) ↪ₑ[Language.graph] Language.Ultrapower.{u, u} D (A ⊕ B) :=
    Eq.mp (congrArg (fun s ↦ @FirstOrder.Language.ElementaryEmbedding Language.graph
        (A ⊕ B) (Language.Ultrapower.{u, u} D (A ⊕ B)) R.toGraphStructure s) hstr.symm)
      (FirstOrder.Language.Ultrapower.elementaryEmbedding Language.graph (A ⊕ B) D)
  exact f_ue.elementarilyEquivalent.symm.trans f_star.elementarilyEquivalent

/-- Conditional isomorphism for Example 2.16 (`main.tex:908-912`): if `#A = ℵ₀ < #B` and
`2 ^ (2 ^ #B) = 2 ^ (2 ^ ℵ₀)`, then for every `#I`-regular ultrafilter `D` on an index set `I` of
cardinality `2 ^ ℵ₀`, the ultrapower `(A ⊕ B)^I / D` has cardinality `#(Ultrafilter (A ⊕ B))` and
is isomorphic to `(ex2Rel A B).ultrafilterExtension` by Theorem 2.14 and Chang–Keisler
uniqueness. -/
theorem example_ex2_nonempty_equiv_of_two_pow_two_pow_eq {A B I : Type u}
    (hA : #A = ℵ₀) (hB : ℵ₀ < #B)
    (hpow : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #B) =
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀))
    {D : Ultrafilter I} (hI : #I = (2 : Cardinal.{u}) ^ ℵ₀)
    (hD : IsRegularUltrafilter D #I) :
    #(Language.Ultrapower D (A ⊕ B)) = #(Ultrafilter (A ⊕ B)) ∧
      Nonempty (@Language.Equiv Language.graph (Ultrafilter (A ⊕ B))
        (Language.Ultrapower D (A ⊕ B))
        (ex2Rel A B).ultrafilterExtension.toGraphStructure
        (ultrapowerRel (ex2Rel A B) D).toGraphStructure) := by
  have hAB_card : #(A ⊕ B) = #B := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, hA]
    exact Cardinal.add_eq_right (le_of_lt hB) (le_of_lt hB)
  have _ : Infinite (A ⊕ B) := Cardinal.infinite_iff.mpr (by rw [hAB_card]; exact le_of_lt hB)
  have huf_card : #(Ultrafilter (A ⊕ B)) = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) := by
    rw [Cardinal.mk_ultrafilter_of_infinite, hAB_card, hpow]
  have hB_le : #B ≤ (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) :=
    (le_of_lt (lt_trans (Cardinal.cantor #B) (Cardinal.cantor ((2 : Cardinal.{u}) ^ #B)))).trans_eq
      hpow
  have hc_inf : ℵ₀ ≤ (2 : Cardinal.{u}) ^ ℵ₀ := le_of_lt (Cardinal.cantor ℵ₀)
  have hI_inf : ℵ₀ ≤ #I := hI ▸ hc_inf
  have hup_le : #(Language.Ultrapower D (A ⊕ B)) ≤
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) := by
    calc #(Language.Ultrapower D (A ⊕ B))
        ≤ #(I → A ⊕ B) := Cardinal.mk_quotient_le
      _ = #(A ⊕ B) ^ #I := by simp
      _ = (#B) ^ ((2 : Cardinal.{u}) ^ ℵ₀) := by rw [hAB_card, hI]
      _ ≤ ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀)) ^ ((2 : Cardinal.{u}) ^ ℵ₀) :=
          Cardinal.power_le_power_right hB_le
      _ = (2 : Cardinal.{u}) ^ (((2 : Cardinal.{u}) ^ ℵ₀) * ((2 : Cardinal.{u}) ^ ℵ₀)) :=
          Cardinal.power_mul.symm
      _ = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) := by
          rw [Cardinal.mul_eq_self hc_inf]
  have hup_ge : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) ≤
      #(Language.Ultrapower D (A ⊕ B)) := by
    have hge :=
      hD.card_ultraproduct_ge (fun _ : I ↦ (Set.univ : Set (A ⊕ B))) (fun _ ↦ by simp [hA])
    rw [Cardinal.lift_id, Cardinal.lift_id, hI] at hge
    exact hge.trans (Cardinal.mk_le_of_injective (f := Subtype.val) Subtype.val_injective)
  have hup_card : #(Language.Ultrapower D (A ⊕ B)) =
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) :=
    le_antisymm hup_le hup_ge
  have hcard_eq : #(Language.Ultrapower D (A ⊕ B)) = #(Ultrafilter (A ⊕ B)) :=
    hup_card.trans huf_card.symm
  have hR_ab : IsAlmostBoundedWith (ex2Rel A B) 1 := ex2Rel_isAlmostBoundedWith A B
  have _ : Finite (infDegreeNodes (ex2Rel A B)) := hR_ab.1.to_subtype
  let _ : Language.graph.Structure (Ultrafilter (A ⊕ B)) :=
    (ex2Rel A B).ultrafilterExtension.toGraphStructure
  let _ : Language.graph.Structure (Language.Ultrapower D (A ⊕ B)) :=
    (ultrapowerRel (ex2Rel A B) D).toGraphStructure
  have hsat_ue : Language.graph.IsSaturated (Ultrafilter (A ⊕ B)) := by
    rw [FirstOrder.Language.isSaturated_iff, huf_card]
    exact thm_sat_ue hR_ab
  have hsat_up : Language.graph.IsSaturated (Language.Ultrapower D (A ⊕ B)) := by
    rw [FirstOrder.Language.isSaturated_iff, hup_card, ← hI]
    exact thm_sat_ultrapower hR_ab D hI_inf hD
  have helem := ex2_elementaryEquivalent_ue_ultrapower A B D
  exact ⟨hcard_eq,
    isSaturated_nonempty_equiv_of_elementarilyEquivalent hsat_ue hsat_up hcard_eq.symm helem⟩

/-- Conditional isomorphism for Example 2.16 (`main.tex:908-912`) under `2 ^ #B = 2 ^ ℵ₀`
(consistent with standard Lean axioms at `#B = ℵ₁`, e.g. under `MA + ¬CH`): every regular
ultrapower over `#I = 2 ^ ℵ₀` satisfies `#(Language.Ultrapower D (A ⊕ B)) = #(Ultrafilter (A ⊕ B))`
yet is isomorphic to `(ex2Rel A B).ultrafilterExtension`. -/
theorem example_ex2_nonempty_equiv_of_two_pow_eq {A B I : Type u}
    (hA : #A = ℵ₀) (hB : ℵ₀ < #B)
    (hpow : (2 : Cardinal.{u}) ^ #B = (2 : Cardinal.{u}) ^ ℵ₀)
    {D : Ultrafilter I} (hI : #I = (2 : Cardinal.{u}) ^ ℵ₀)
    (hD : IsRegularUltrafilter D #I) :
    #(Language.Ultrapower D (A ⊕ B)) = #(Ultrafilter (A ⊕ B)) ∧
      Nonempty (@Language.Equiv Language.graph (Ultrafilter (A ⊕ B))
        (Language.Ultrapower D (A ⊕ B))
        (ex2Rel A B).ultrafilterExtension.toGraphStructure
        (ultrapowerRel (ex2Rel A B) D).toGraphStructure) :=
  example_ex2_nonempty_equiv_of_two_pow_two_pow_eq hA hB (congrArg ((2 : Cardinal.{u}) ^ ·) hpow)
    hI hD

/-- Sharp characterization of Example 2.16 (`main.tex:908-912`): for `#A = ℵ₀ < #B`, non-isomorphism
between `(ex2Rel A B).ultrafilterExtension` and every regular ultrapower of `(A ⊕ B)` of cardinality
`#(Ultrafilter (A ⊕ B))` holds if and only if `2 ^ (2 ^ ℵ₀) < 2 ^ (2 ^ #B)`. -/
theorem example_ex2_forall_isEmpty_equiv_iff {A B : Type u}
    (hA : #A = ℵ₀) (hB : ℵ₀ < #B) :
    (∀ (I : Type u) (D : Ultrafilter I),
        IsRegularUltrafilter D #I →
        #(Language.Ultrapower D (A ⊕ B)) = #(Ultrafilter (A ⊕ B)) →
        IsEmpty (@Language.Equiv Language.graph (Ultrafilter (A ⊕ B))
          (Language.Ultrapower D (A ⊕ B))
          (ex2Rel A B).ultrafilterExtension.toGraphStructure
          (ultrapowerRel (ex2Rel A B) D).toGraphStructure)) ↔
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) <
        (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #B) := by
  refine ⟨fun hall ↦ ?_, fun hlt I D hD hcard_eq ↦ (example_ex2 hA hB hD hcard_eq).2.2 hlt⟩
  by_contra hnot_lt
  have hle : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) ≤
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #B) :=
    Cardinal.power_le_power_left (by simp)
      (Cardinal.power_le_power_left (by simp) (le_of_lt hB))
  have hpow2 : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #B) =
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) :=
    le_antisymm (not_lt.mp hnot_lt) hle
  obtain ⟨I, D, hI, hD⟩ :=
    exists_isRegularUltrafilter_mk_eq (le_of_lt (Cardinal.cantor (ℵ₀ : Cardinal.{u})))
  obtain ⟨hcard_eq, ⟨e⟩⟩ :=
    example_ex2_nonempty_equiv_of_two_pow_two_pow_eq hA hB hpow2 hI hD
  exact (hall I D hD hcard_eq).false e

/-- Under `#A = ℵ₀ < #B` and `2 ^ #B = 2 ^ ℵ₀`, the unguarded claim of Example 2.16
(`main.tex:908-910`) that every regular ultrapower of cardinality `#(Ultrafilter (A ⊕ B))` is
non-isomorphic to `(ex2Rel A B).ultrafilterExtension` is false. -/
theorem not_forall_example_ex2_isEmpty_equiv_of_two_pow_eq {A B : Type u}
    (hA : #A = ℵ₀) (hB : ℵ₀ < #B)
    (hpow : (2 : Cardinal.{u}) ^ #B = (2 : Cardinal.{u}) ^ ℵ₀) :
    ¬ ∀ (I : Type u) (D : Ultrafilter I),
        IsRegularUltrafilter D #I →
        #(Language.Ultrapower D (A ⊕ B)) = #(Ultrafilter (A ⊕ B)) →
        IsEmpty (@Language.Equiv Language.graph (Ultrafilter (A ⊕ B))
          (Language.Ultrapower D (A ⊕ B))
          (ex2Rel A B).ultrafilterExtension.toGraphStructure
          (ultrapowerRel (ex2Rel A B) D).toGraphStructure) := by
  rw [example_ex2_forall_isEmpty_equiv_iff hA hB, hpow]
  exact lt_irrefl _

end Example216

/-! ### Proposition 2.17 (`prop:3.4.6`) -/

section Proposition217

/-- The set
$V_n = \{w \in A : \langle w \rangle_S^n \cong_P \langle u \rangle_{S^{\mathrm{ue}}}^n\}$
of worlds in `A` whose pointed `(S, n)`-ball is `P`-isomorphic to that of `u`. -/
def ballIsoWitnesses {A : Type u} {R : SetRel A A} {d : ℕ}
    (_hR : IsAlmostBoundedWith R d) (u : Ultrafilter A) (n : ℕ) : Set A :=
  {w : A | Nonempty (PointedPBallIso (boundedPart R) (infEdges R)
    (fun t : infDegreeNodes R ↦ t.1) (boundedPart R).ultrafilterExtension
    (infEdges R).ultrafilterExtension (fun t : infDegreeNodes R ↦ pure t.1) n w u)}

/-- Definitional expansion of `ballIsoWitnesses`. -/
theorem ballIsoWitnesses_def {A : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) (u : Ultrafilter A) (n : ℕ) :
    ballIsoWitnesses hR u n =
      {w : A | Nonempty (PointedPBallIso (boundedPart R) (infEdges R)
        (fun t : infDegreeNodes R ↦ t.1) (boundedPart R).ultrafilterExtension
        (infEdges R).ultrafilterExtension (fun t : infDegreeNodes R ↦ pure t.1) n w u)} := rfl

/-- Membership characterization for `ballIsoWitnesses`. -/
@[simp, grind =]
theorem mem_ballIsoWitnesses_iff {A : Type u} {R : SetRel A A} {d : ℕ}
    {hR : IsAlmostBoundedWith R d} {u : Ultrafilter A} {n : ℕ} {w : A} :
    w ∈ ballIsoWitnesses hR u n ↔
      Nonempty (PointedPBallIso (boundedPart R) (infEdges R)
        (fun t : infDegreeNodes R ↦ t.1) (boundedPart R).ultrafilterExtension
        (infEdges R).ultrafilterExtension (fun t : infDegreeNodes R ↦ pure t.1) n w u) := Iff.rfl

/-- The $\cong_P$-isomorphism class
$\{v \in \mathrm{Uf}(A) : \langle u \rangle_{S^{\mathrm{ue}}}^\omega \cong_P
\langle v \rangle_{S^{\mathrm{ue}}}^\omega\}$ of `u`. -/
def pOmegaIsoClass {A : Type u} {R : SetRel A A} {d : ℕ}
    (_hR : IsAlmostBoundedWith R d) (u : Ultrafilter A) : Set (Ultrafilter A) :=
  {v : Ultrafilter A | Nonempty (PointedPOmegaIso (boundedPart R).ultrafilterExtension
    (infEdges R).ultrafilterExtension (fun t : infDegreeNodes R ↦ pure t.1)
    (boundedPart R).ultrafilterExtension (infEdges R).ultrafilterExtension
    (fun t : infDegreeNodes R ↦ pure t.1) u v)}

/-- Definitional expansion of `pOmegaIsoClass`. -/
theorem pOmegaIsoClass_def {A : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) (u : Ultrafilter A) :
    pOmegaIsoClass hR u =
      {v : Ultrafilter A | Nonempty (PointedPOmegaIso (boundedPart R).ultrafilterExtension
        (infEdges R).ultrafilterExtension (fun t : infDegreeNodes R ↦ pure t.1)
        (boundedPart R).ultrafilterExtension (infEdges R).ultrafilterExtension
        (fun t : infDegreeNodes R ↦ pure t.1) u v)} := rfl

/-- Membership characterization for `pOmegaIsoClass`. -/
@[simp, grind =]
theorem mem_pOmegaIsoClass_iff {A : Type u} {R : SetRel A A} {d : ℕ}
    {hR : IsAlmostBoundedWith R d} {u v : Ultrafilter A} :
    v ∈ pOmegaIsoClass hR u ↔
      Nonempty (PointedPOmegaIso (boundedPart R).ultrafilterExtension
        (infEdges R).ultrafilterExtension (fun t : infDegreeNodes R ↦ pure t.1)
        (boundedPart R).ultrafilterExtension (infEdges R).ultrafilterExtension
        (fun t : infDegreeNodes R ↦ pure t.1) u v) := Iff.rfl

/-- `ballIsoWitnesses hR u` is antitone in the ball radius `n`. -/
theorem ballIsoWitnesses_anti {A : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) (u : Ultrafilter A) (n : ℕ) :
    ballIsoWitnesses hR u (n + 1) ⊆ ballIsoWitnesses hR u n := fun _ ⟨f⟩ ↦
  ⟨f.restrict (Nat.le_succ n)⟩

/-- `ballIsoWitnesses hR u` is antitone with respect to `m ≤ n`. -/
theorem ballIsoWitnesses_anti_le {A : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) (u : Ultrafilter A) {m n : ℕ} (hmn : m ≤ n) :
    ballIsoWitnesses hR u n ⊆ ballIsoWitnesses hR u m := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | @step k _ ih => exact (ballIsoWitnesses_anti hR u k).trans ih

/-- Every witness set `ballIsoWitnesses hR u n` belongs to `u`. -/
theorem ballIsoWitnesses_mem_self {A : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) (u : Ultrafilter A) (n : ℕ) :
    ballIsoWitnesses hR u n ∈ u := by
  classical
  have hB_fin : (reachBall (boundedPart R).ultrafilterExtension n u).Finite :=
    (isBoundedWith_boundedPart hR).ultrafilterExtension.finite_reachBall n u
  obtain ⟨D_n, hD_n⟩ := exists_distinguishing_sets_of_finite hB_fin
  have hlos := lemma_local_los_almost_bounded hR u n D_n hD_n
  refine Filter.mem_of_superset hlos fun w ⟨f, _⟩ ↦ ?_
  exact ⟨f.symm⟩

/-- Every witness set `ballIsoWitnesses hR u n` belongs to every `v ∈ pOmegaIsoClass hR u`. -/
theorem ballIsoWitnesses_mem_of_mem_pOmegaIsoClass {A : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) {u v : Ultrafilter A} (hv : v ∈ pOmegaIsoClass hR u)
    (n : ℕ) :
    ballIsoWitnesses hR u n ∈ v := by
  obtain ⟨η⟩ := hv
  refine Filter.mem_of_superset (ballIsoWitnesses_mem_self hR v n) fun w ⟨g⟩ ↦ ?_
  exact ⟨g.trans (η.toBallIso n).symm⟩

private lemma card_pOmegaIsoClass_le {A : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) (u : Ultrafilter A) (m : ℕ)
    (hinf : ℵ₀ ≤ #(ballIsoWitnesses hR u m)) :
    #(pOmegaIsoClass hR u) ≤
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #(ballIsoWitnesses hR u m)) := by
  let Vm := ballIsoWitnesses hR u m
  let toUf : pOmegaIsoClass hR u → Ultrafilter Vm := fun v ↦
    v.1.comap Subtype.val_injective (by
      rw [Subtype.range_val]
      exact ballIsoWitnesses_mem_of_mem_pOmegaIsoClass hR v.2 m)
  have htoUf_inj : Function.Injective toUf := by
    intro v₁ v₂ h
    apply Subtype.ext
    apply Ultrafilter.coe_inj.mp
    ext S
    have hmem₁ : Vm ∈ v₁.1 := ballIsoWitnesses_mem_of_mem_pOmegaIsoClass hR v₁.2 m
    have hmem₂ : Vm ∈ v₂.1 := ballIsoWitnesses_mem_of_mem_pOmegaIsoClass hR v₂.2 m
    have hpre : (Subtype.val ⁻¹' S : Set Vm) ∈ toUf v₁ ↔ (Subtype.val ⁻¹' S : Set Vm) ∈ toUf v₂ :=
      by rw [h]
    simp only [toUf, Ultrafilter.mem_comap] at hpre
    have himg : ∀ (v : Ultrafilter A), Vm ∈ v → (Subtype.val '' (Subtype.val ⁻¹' S : Set Vm) ∈ v ↔
        S ∈ v) := by
      intro v hvVm
      rw [Subtype.image_preimage_val]
      exact ⟨fun hVS ↦ Filter.mem_of_superset hVS Set.inter_subset_right,
        fun hS ↦ Filter.inter_mem hvVm hS⟩
    rwa [himg v₁.1 hmem₁, himg v₂.1 hmem₂] at hpre
  have _ : Infinite Vm := Cardinal.infinite_iff.mpr hinf
  calc #(pOmegaIsoClass hR u)
      ≤ #(Ultrafilter Vm) := Cardinal.mk_le_of_injective htoUf_inj
    _ = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #Vm) := Cardinal.mk_ultrafilter_of_infinite

private lemma exists_card_two_split {A : Type u} {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam)
    {X : Set A} (hX : #X = lam) :
    ∃ X₀ X₁ : Set A, X₀ ⊆ X ∧ X₁ ⊆ X ∧ X₀ ∪ X₁ = X ∧ Disjoint X₀ X₁ ∧
      #X₀ = lam ∧ #X₁ = lam := by
  have hsum : #(X ⊕ X) = #X := by
    rw [Cardinal.mk_sum, hX]
    simp only [Cardinal.lift_id]
    exact Cardinal.add_eq_self hlam
  obtain ⟨e⟩ := Cardinal.eq.mp hsum
  let X₀ : Set A := Subtype.val '' Set.range (fun x : X ↦ e (Sum.inl x))
  let X₁ : Set A := Subtype.val '' Set.range (fun x : X ↦ e (Sum.inr x))
  refine ⟨X₀, X₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact (e (Sum.inl x)).2
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact (e (Sum.inr x)).2
  · ext a
    refine ⟨?_, fun ha ↦ ?_⟩
    · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨x, rfl⟩, rfl⟩)
      · exact (e (Sum.inl x)).2
      · exact (e (Sum.inr x)).2
    · cases h : e.symm ⟨a, ha⟩ with
      | inl x =>
        left
        refine ⟨e (Sum.inl x), ⟨x, rfl⟩, ?_⟩
        have h' : e (Sum.inl x) = ⟨a, ha⟩ := by rw [← h, e.apply_symm_apply]
        exact congrArg Subtype.val h'
      | inr x =>
        right
        refine ⟨e (Sum.inr x), ⟨x, rfl⟩, ?_⟩
        have h' : e (Sum.inr x) = ⟨a, ha⟩ := by rw [← h, e.apply_symm_apply]
        exact congrArg Subtype.val h'
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨x₀, rfl⟩, rfl⟩ ⟨_, ⟨x₁, rfl⟩, heq⟩
    have hsub : e (Sum.inl x₀) = e (Sum.inr x₁) := Subtype.ext heq.symm
    exact Sum.inl_ne_inr (e.injective hsub)
  · have hbij : Function.Bijective (fun x : X ↦
        (⟨(e (Sum.inl x)).1, ⟨e (Sum.inl x), ⟨x, rfl⟩, rfl⟩⟩ : X₀)) := by
      refine ⟨fun x₁ x₂ h ↦ ?_, fun ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩⟩ ↦ ⟨x, rfl⟩⟩
      have hval : (e (Sum.inl x₁)).1 = (e (Sum.inl x₂)).1 :=
        congrArg (Subtype.val : X₀ → A) h
      exact Sum.inl.inj (e.injective (Subtype.ext hval))
    rw [← hX]
    exact (Cardinal.mk_congr (Equiv.ofBijective _ hbij)).symm
  · have hbij : Function.Bijective (fun x : X ↦
        (⟨(e (Sum.inr x)).1, ⟨e (Sum.inr x), ⟨x, rfl⟩, rfl⟩⟩ : X₁)) := by
      refine ⟨fun x₁ x₂ h ↦ ?_, fun ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩⟩ ↦ ⟨x, rfl⟩⟩
      have hval : (e (Sum.inr x₁)).1 = (e (Sum.inr x₂)).1 :=
        congrArg (Subtype.val : X₁ → A) h
      exact Sum.inr.inj (e.injective (Subtype.ext hval))
    rw [← hX]
    exact (Cardinal.mk_congr (Equiv.ofBijective _ hbij)).symm

private lemma exists_stable_card_split {A : Type u} {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam)
    {V : ℕ → Set A} (hV_anti : ∀ {p q : ℕ}, p ≤ q → V q ⊆ V p)
    {r : ℕ} {X : Set A} (_hX_sub : X ⊆ V r) (hX_card : #X = lam)
    (hX_stable : ∀ l ≥ r, #((V l ∩ X : Set A)) = lam) :
    ∃ S' Z' : Set A, S' ⊆ X ∧ Z' ⊆ X ∧ Disjoint Z' S' ∧
      #S' = lam ∧ #Z' = lam ∧ ∀ l ≥ r, #((V l ∩ S' : Set A)) = lam := by
  obtain ⟨X₀, X₁, hX₀_sub, hX₁_sub, hunion, hdisj, hX₀_card, hX₁_card⟩ :=
    exists_card_two_split hlam hX_card
  by_cases h0 : ∀ l ≥ r, #((V l ∩ X₀ : Set A)) = lam
  · exact ⟨X₀, X₁, hX₀_sub, hX₁_sub, hdisj.symm, hX₀_card, hX₁_card, h0⟩
  · push Not at h0
    obtain ⟨l₀, hl₀_ge, hl₀_ne⟩ := h0
    have hl₀_lt : #((V l₀ ∩ X₀ : Set A)) < lam := by
      refine lt_of_le_of_ne ?_ hl₀_ne
      rw [← hX₀_card]
      exact Cardinal.mk_le_of_injective (Set.inclusion_injective Set.inter_subset_right)
    refine ⟨X₁, X₀, hX₁_sub, hX₀_sub, hdisj, hX₁_card, hX₀_card, fun l hl_ge ↦ ?_⟩
    by_contra hl_ne
    have hl_lt : #((V l ∩ X₁ : Set A)) < lam := by
      refine lt_of_le_of_ne ?_ hl_ne
      rw [← hX₁_card]
      exact Cardinal.mk_le_of_injective (Set.inclusion_injective Set.inter_subset_right)
    let l' := max l₀ l
    have hl'_ge : r ≤ l' := le_trans hl₀_ge (le_max_left l₀ l)
    have hsub0 : V l' ∩ X₀ ⊆ V l₀ ∩ X₀ :=
      fun _ ha ↦ ⟨hV_anti (le_max_left l₀ l) ha.1, ha.2⟩
    have hsub1 : V l' ∩ X₁ ⊆ V l ∩ X₁ :=
      fun _ ha ↦ ⟨hV_anti (le_max_right l₀ l) ha.1, ha.2⟩
    have hl'_0 : #((V l' ∩ X₀ : Set A)) < lam :=
      lt_of_le_of_lt (Cardinal.mk_le_of_injective (Set.inclusion_injective hsub0)) hl₀_lt
    have hl'_1 : #((V l' ∩ X₁ : Set A)) < lam :=
      lt_of_le_of_lt (Cardinal.mk_le_of_injective (Set.inclusion_injective hsub1)) hl_lt
    have hunion' : (V l' ∩ X : Set A) = (V l' ∩ X₀ : Set A) ∪ (V l' ∩ X₁ : Set A) := by
      rw [← hunion, Set.inter_union_distrib_left]
    have hle_sum : #((V l' ∩ X : Set A)) ≤ #((V l' ∩ X₀ : Set A)) + #((V l' ∩ X₁ : Set A)) := by
      rw [hunion']
      exact Cardinal.mk_union_le _ _
    have hsum_lt : #((V l' ∩ X₀ : Set A)) + #((V l' ∩ X₁ : Set A)) < lam :=
      Cardinal.add_lt_of_lt hlam hl'_0 hl'_1
    rw [hX_stable l' hl'_ge] at hle_sum
    exact not_lt_of_ge hle_sum hsum_lt

private lemma exists_disjoint_witness_seq {A : Type u} {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam)
    {V : ℕ → Set A} (hV_anti : ∀ {p q : ℕ}, p ≤ q → V q ⊆ V p)
    (m : ℕ) (hV_card : ∀ k ≥ m, #(V k) = lam) :
    ∃ Z : ℕ → Set A, (∀ t : ℕ, Z t ⊆ V (m + t)) ∧ (∀ t : ℕ, #(Z t) = lam) ∧
      Pairwise (Function.onFun Disjoint Z) := by
  classical
  let Step (t : ℕ) := {p : Set A × Set A //
    p.1 ⊆ V (m + t) ∧ p.2 ⊆ V (m + t) ∧ Disjoint p.2 p.1 ∧
    #p.1 = lam ∧ #p.2 = lam ∧ ∀ l ≥ m + t, #((V l ∩ p.1 : Set A)) = lam}
  have hbase_stable : ∀ l ≥ m + 0, #((V l ∩ V (m + 0) : Set A)) = lam := by
    intro l hl
    have heq : (V l ∩ V (m + 0) : Set A) = V l := Set.inter_eq_left.mpr (hV_anti hl)
    rw [heq]
    exact hV_card l (by omega)
  have hex0 := exists_stable_card_split hlam hV_anti Set.Subset.rfl (hV_card (m + 0) (by omega))
    hbase_stable
  let step0 : Step 0 :=
    ⟨(Classical.choose hex0, Classical.choose (Classical.choose_spec hex0)),
      Classical.choose_spec (Classical.choose_spec hex0)⟩
  have hsucc_ex : ∀ (t : ℕ) (prev : Step t),
      ∃ p : Set A × Set A,
        p.1 ⊆ V (m + (t + 1)) ∧ p.2 ⊆ V (m + (t + 1)) ∧ Disjoint p.2 p.1 ∧
        #p.1 = lam ∧ #p.2 = lam ∧ ∀ l ≥ m + (t + 1), #((V l ∩ p.1 : Set A)) = lam ∧
        p.1 ⊆ prev.1.1 ∧ p.2 ⊆ prev.1.1 := by
    intro t prev
    obtain ⟨hS_sub, _, _, _, _, hS_stable⟩ := prev.2
    let W : Set A := V (m + (t + 1)) ∩ prev.1.1
    have hW_card : #W = lam := hS_stable (m + (t + 1)) (by omega)
    have hW_stable : ∀ l ≥ m + (t + 1), #((V l ∩ W : Set A)) = lam := by
      intro l hl
      have heq : (V l ∩ W : Set A) = (V l ∩ prev.1.1 : Set A) := by
        ext a
        simp only [W, Set.mem_inter_iff]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hV_anti hl h1, h3⟩⟩
      rw [heq]
      exact hS_stable l (by omega)
    obtain ⟨S', Z', hS'W, hZ'W, hdisj', hS'c, hZ'c, hS'st⟩ :=
      exists_stable_card_split hlam hV_anti Set.inter_subset_left hW_card hW_stable
    exact ⟨(S', Z'), hS'W.trans Set.inter_subset_left, hZ'W.trans Set.inter_subset_left,
      hdisj', hS'c, hZ'c, fun l hl ↦ ⟨hS'st l hl, hS'W.trans Set.inter_subset_right,
        hZ'W.trans Set.inter_subset_right⟩⟩
  let seq : ∀ t : ℕ, Step t := Nat.rec step0 fun t prev ↦
    ⟨Classical.choose (hsucc_ex t prev),
      let hs := Classical.choose_spec (hsucc_ex t prev)
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun l hl ↦ (hs.2.2.2.2.2 l hl).1⟩⟩
  have hS_step : ∀ t : ℕ, (seq (t + 1)).1.1 ⊆ (seq t).1.1 := fun t ↦
    ((Classical.choose_spec (hsucc_ex t (seq t))).2.2.2.2.2 (m + (t + 1)) le_rfl).2.1
  have hZ_step : ∀ t : ℕ, (seq (t + 1)).1.2 ⊆ (seq t).1.1 := fun t ↦
    ((Classical.choose_spec (hsucc_ex t (seq t))).2.2.2.2.2 (m + (t + 1)) le_rfl).2.2
  have hS_anti : ∀ {a b : ℕ}, a ≤ b → (seq b).1.1 ⊆ (seq a).1.1 := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hS_step k).trans ih
  refine ⟨fun t ↦ (seq t).1.2, fun t ↦ (seq t).2.2.1, fun t ↦ (seq t).2.2.2.2.2.1, ?_⟩
  intro t₁ t₂ hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
  have hdisj₁ : Disjoint (seq t₁).1.2 (seq t₁).1.1 := (seq t₁).2.2.2.1
  have hZ₂_sub : (seq t₂).1.2 ⊆ (seq t₁).1.1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact (hZ_step (t₁ + k)).trans (hS_anti (by omega))
  exact Disjoint.mono_right hZ₂_sub hdisj₁

private lemma le_card_pOmegaIsoClass {A : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) (u : Ultrafilter A) (m : ℕ)
    (hlam : ℵ₀ ≤ #(ballIsoWitnesses hR u m))
    (hmin : ∀ n : ℕ, #(ballIsoWitnesses hR u m) ≤ #(ballIsoWitnesses hR u n)) :
    (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #(ballIsoWitnesses hR u m)) ≤
      #(pOmegaIsoClass hR u) := by
  classical
  let V : ℕ → Set A := ballIsoWitnesses hR u
  let lam : Cardinal.{u} := #(V m)
  have hV_card : ∀ k ≥ m, #(V k) = lam := fun k hk ↦
    le_antisymm (Cardinal.mk_le_mk_of_subset (ballIsoWitnesses_anti_le hR u hk)) (hmin k)
  obtain ⟨Z, hZ_sub, hZ_card, hZ_disj⟩ :=
    exists_disjoint_witness_seq hlam (fun h ↦ ballIsoWitnesses_anti_le hR u h) m hV_card
  have hex_ind : ∀ t : ℕ, ∃ ℱ : Set (Set (Z t)),
      Set.IsIndependentFamily ℱ ∧ #ℱ = (2 : Cardinal.{u}) ^ lam := by
    intro t
    have _ : Infinite (Z t) := Cardinal.infinite_iff.mpr (by rw [hZ_card t]; exact hlam)
    obtain ⟨ℱ, hℱ_ind, hℱ_card⟩ := Set.exists_isIndependentFamily_card_two_pow (Z t)
    rw [hZ_card t] at hℱ_card
    exact ⟨ℱ, hℱ_ind, hℱ_card⟩
  let ℱ : ∀ t : ℕ, Set (Set (Z t)) := fun t ↦ Classical.choose (hex_ind t)
  have hℱ_ind : ∀ t : ℕ, Set.IsIndependentFamily (ℱ t) :=
    fun t ↦ (Classical.choose_spec (hex_ind t)).1
  have hℱ_card : ∀ t : ℕ, #(ℱ t) = (2 : Cardinal.{u}) ^ lam :=
    fun t ↦ (Classical.choose_spec (hex_ind t)).2
  let eℱ : ∀ t : ℕ, ℱ 0 ≃ ℱ t := fun t ↦
    Classical.choice (Cardinal.eq.mp ((hℱ_card 0).trans (hℱ_card t).symm))
  let Z_union : Set A := ⋃ t : ℕ, Z t
  let Φ : ℱ 0 → Set A := fun X ↦ ⋃ t : ℕ, Subtype.val '' ((eℱ t X).1 : Set (Z t))
  have hΦ_sub : ∀ X : ℱ 0, Φ X ⊆ Z_union := by
    rintro X _ ⟨_, ⟨t, rfl⟩, z, _, rfl⟩
    exact Set.mem_iUnion.mpr ⟨t, z.2⟩
  have hΦ_pre : ∀ (t : ℕ) (X : ℱ 0),
      (Subtype.val ⁻¹' Φ X : Set (Z t)) = ((eℱ t X).1 : Set (Z t)) := by
    intro t X
    ext z
    simp only [Set.mem_preimage, Φ, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨s, y, hy, heq⟩
      have hst : s = t := by
        by_contra hne
        exact Set.disjoint_left.mp (hZ_disj hne) (heq ▸ y.2) z.2
      subst hst
      obtain rfl : y = z := Subtype.ext heq
      exact hy
    · intro hz
      exact ⟨t, z, hz, rfl⟩
  have hΦ_compl_pre : ∀ (t : ℕ) (X : ℱ 0),
      (Subtype.val ⁻¹' (Z_union \ Φ X) : Set (Z t)) = ((eℱ t X).1)ᶜ := by
    intro t X
    ext z
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_compl_iff]
    rw [← hΦ_pre t X]
    exact ⟨fun ⟨_, hnot⟩ ↦ hnot, fun hnot ↦ ⟨Set.mem_iUnion.mpr ⟨t, z.2⟩, hnot⟩⟩
  have hcomb_nonempty : ∀ (I J : Finset (ℱ 0)), Disjoint I J → ∀ t : ℕ,
      (((⋂ X ∈ I, Φ X) ∩ (⋂ Y ∈ J, (Z_union \ Φ Y))) ∩ Z t).Nonempty := by
    intro I J hIJ t
    have hinj_t : Function.Injective (fun X : ℱ 0 ↦ (eℱ t X).1) :=
      fun X₁ X₂ h ↦ (eℱ t).injective (Subtype.ext h)
    have hcard_comb := (hℱ_ind t).card_biInter_compl_of_injective hinj_t
      (by rintro _ ⟨X, rfl⟩; exact (eℱ t X).2) hIJ
    rw [hZ_card t] at hcard_comb
    have hne_comb : ((⋂ X ∈ I, (eℱ t X).1) ∩ (⋂ Y ∈ J, ((eℱ t Y).1)ᶜ) : Set (Z t)).Nonempty := by
      have hne0 : #((⋂ X ∈ I, (eℱ t X).1) ∩ (⋂ Y ∈ J, ((eℱ t Y).1)ᶜ) : Set (Z t)) ≠ 0 := by
        rw [hcard_comb]
        exact ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hlam)
      exact Set.nonempty_coe_sort.mp (Cardinal.mk_ne_zero_iff.mp hne0)
    obtain ⟨z, hzI, hzJ⟩ := hne_comb
    refine ⟨z.1, ⟨?_, ?_⟩, z.2⟩
    · refine Set.mem_iInter₂.mpr fun X hXI ↦ ?_
      have hzX : z ∈ (eℱ t X).1 := Set.mem_iInter₂.mp hzI X hXI
      rwa [← hΦ_pre t X] at hzX
    · refine Set.mem_iInter₂.mpr fun Y hYJ ↦ ?_
      have hzY : z ∈ ((eℱ t Y).1)ᶜ := Set.mem_iInter₂.mp hzJ Y hYJ
      rwa [← hΦ_compl_pre t Y] at hzY
  let choiceSet : (ℱ 0 → Bool) → ℱ 0 → Set A := fun f X ↦
    if f X then Φ X else (Z_union \ Φ X)
  have hfip : ∀ f : ℱ 0 → Bool,
      Ultrafilter.HasFiniteIntersectionProperty
        (Set.range (choiceSet f) ∪ Set.range (fun t : ℕ ↦ V (m + t))) := by
    intro f G hG_sub
    let G_pos : Finset (Set A) := G.filter fun S ↦ ∃ X : ℱ 0, f X = true ∧ Φ X = S
    let G_neg : Finset (Set A) := G.filter fun S ↦ ∃ X : ℱ 0, f X = false ∧ Z_union \ Φ X = S
    let G_V : Finset (Set A) := G.filter fun S ↦ ∃ t : ℕ, V (m + t) = S
    have hex_pos : ∀ S : G_pos, ∃ X : ℱ 0, f X = true ∧ Φ X = S.1 :=
      fun S ↦ (Finset.mem_filter.mp S.2).2
    have hex_neg : ∀ S : G_neg, ∃ X : ℱ 0, f X = false ∧ Z_union \ Φ X = S.1 :=
      fun S ↦ (Finset.mem_filter.mp S.2).2
    have hex_V : ∀ S : G_V, ∃ t : ℕ, V (m + t) = S.1 :=
      fun S ↦ (Finset.mem_filter.mp S.2).2
    let I : Finset (ℱ 0) := Finset.univ.image fun S : G_pos ↦ Classical.choose (hex_pos S)
    let J : Finset (ℱ 0) := Finset.univ.image fun S : G_neg ↦ Classical.choose (hex_neg S)
    let T : Finset ℕ := Finset.univ.image fun S : G_V ↦ Classical.choose (hex_V S)
    have hIJ : Disjoint I J := by
      rw [Finset.disjoint_left]
      intro X hXI hXJ
      obtain ⟨S₁, _, rfl⟩ := Finset.mem_image.mp hXI
      obtain ⟨S₂, _, hXeq⟩ := Finset.mem_image.mp hXJ
      have htrue : f (Classical.choose (hex_pos S₁)) = true :=
        (Classical.choose_spec (hex_pos S₁)).1
      have hfalse : f (Classical.choose (hex_neg S₂)) = false :=
        (Classical.choose_spec (hex_neg S₂)).1
      rw [hXeq, htrue] at hfalse
      exact Bool.noConfusion hfalse
    let t₀ : ℕ := T.sup id
    obtain ⟨a, ⟨haI, haJ⟩, haZ⟩ := hcomb_nonempty I J hIJ t₀
    refine ⟨a, Set.mem_iInter₂.mpr fun S hSG ↦ ?_⟩
    rcases hG_sub hSG with ⟨X, rfl⟩ | ⟨t, rfl⟩
    · by_cases hfX : f X = true
      · have hS_pos : choiceSet f X ∈ G_pos :=
          Finset.mem_filter.mpr ⟨hSG, X, hfX, by simp [choiceSet, hfX]⟩
        let X' := Classical.choose (hex_pos ⟨choiceSet f X, hS_pos⟩)
        have hX'_eq : Φ X' = choiceSet f X :=
          (Classical.choose_spec (hex_pos ⟨choiceSet f X, hS_pos⟩)).2
        have hX'_mem : X' ∈ I :=
          Finset.mem_image.mpr ⟨⟨choiceSet f X, hS_pos⟩, Finset.mem_univ _, rfl⟩
        rw [← hX'_eq]
        exact Set.mem_iInter₂.mp haI X' hX'_mem
      · have hfX' : f X = false := Bool.eq_false_iff.mpr hfX
        have hS_neg : choiceSet f X ∈ G_neg :=
          Finset.mem_filter.mpr ⟨hSG, X, hfX', by simp [choiceSet, hfX']⟩
        let Y' := Classical.choose (hex_neg ⟨choiceSet f X, hS_neg⟩)
        have hY'_eq : Z_union \ Φ Y' = choiceSet f X :=
          (Classical.choose_spec (hex_neg ⟨choiceSet f X, hS_neg⟩)).2
        have hY'_mem : Y' ∈ J :=
          Finset.mem_image.mpr ⟨⟨choiceSet f X, hS_neg⟩, Finset.mem_univ _, rfl⟩
        rw [← hY'_eq]
        exact Set.mem_iInter₂.mp haJ Y' hY'_mem
    · have hS_V : V (m + t) ∈ G_V := Finset.mem_filter.mpr ⟨hSG, t, rfl⟩
      let t' := Classical.choose (hex_V ⟨V (m + t), hS_V⟩)
      have ht'_eq : V (m + t') = V (m + t) := Classical.choose_spec (hex_V ⟨V (m + t), hS_V⟩)
      have ht'_mem : t' ∈ T :=
        Finset.mem_image.mpr ⟨⟨V (m + t), hS_V⟩, Finset.mem_univ _, rfl⟩
      have ht'_le : t' ≤ t₀ := Finset.le_sup (f := id) ht'_mem
      change a ∈ V (m + t)
      rw [← ht'_eq]
      exact ballIsoWitnesses_anti_le hR u (by omega : m + t' ≤ m + t₀) (hZ_sub t₀ haZ)
  let extU : (ℱ 0 → Bool) → Ultrafilter A := fun f ↦
    Classical.choose (hfip f).exists_ultrafilter
  have hextU_sub : ∀ (f : ℱ 0 → Bool) (S : Set A),
      S ∈ Set.range (choiceSet f) ∪ Set.range (fun t : ℕ ↦ V (m + t)) → S ∈ extU f :=
    fun f ↦ Classical.choose_spec (hfip f).exists_ultrafilter
  let S_orig := boundedPart R
  let P_orig := infEdges R
  let d_orig : infDegreeNodes R → A := fun t ↦ t.1
  let S_ue := S_orig.ultrafilterExtension
  let P_ue := P_orig.ultrafilterExtension
  let d_ue : infDegreeNodes R → Ultrafilter A := fun t ↦ pure t.1
  have hextU_mem : ∀ f : ℱ 0 → Bool, extU f ∈ pOmegaIsoClass hR u := by
    intro f
    refine nonempty_pointedPOmegaIso_of_forall_ball
      ((isBoundedWith_boundedPart hR).ultrafilterExtension.finite_reachBall · u) fun n ↦ ?_
    have hVn_mem : V n ∈ extU f :=
      Filter.mem_of_superset (hextU_sub f _ (Or.inr ⟨n, rfl⟩))
        (ballIsoWitnesses_anti_le hR u (Nat.le_add_left n m))
    have hB_fin : (reachBall S_ue n (extU f)).Finite :=
      (isBoundedWith_boundedPart hR).ultrafilterExtension.finite_reachBall n (extU f)
    obtain ⟨D_n, hD_n⟩ := exists_distinguishing_sets_of_finite hB_fin
    have hlos := lemma_local_los_almost_bounded hR (extU f) n D_n hD_n
    obtain ⟨w, ⟨g, _⟩, ⟨h⟩⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hlos hVn_mem)
    exact ⟨(g.trans h).symm⟩
  have hextU_inj : Function.Injective extU := by
    intro f₁ f₂ hfeq
    by_contra hne
    have hex_X : ∃ X : ℱ 0, f₁ X ≠ f₂ X := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨X, hX⟩ := hex_X
    have hc₁ : choiceSet f₁ X ∈ extU f₁ := hextU_sub f₁ _ (Or.inl ⟨X, rfl⟩)
    have hc₂ : choiceSet f₂ X ∈ extU f₂ := hextU_sub f₂ _ (Or.inl ⟨X, rfl⟩)
    rw [hfeq] at hc₁
    have hinter : choiceSet f₁ X ∩ choiceSet f₂ X ∈ extU f₂ := Filter.inter_mem hc₁ hc₂
    obtain ⟨a, ha₁, ha₂⟩ := Ultrafilter.nonempty_of_mem hinter
    dsimp only [choiceSet] at ha₁ ha₂
    cases hf₁X : f₁ X <;> cases hf₂X : f₂ X
    · exact hX (hf₁X.trans hf₂X.symm)
    · rw [hf₁X] at ha₁; rw [hf₂X] at ha₂; simp only [Bool.false_eq_true, ↓reduceIte] at ha₁ ha₂
      exact ha₁.2 ha₂
    · rw [hf₁X] at ha₁; rw [hf₂X] at ha₂; simp only [Bool.false_eq_true, ↓reduceIte] at ha₁ ha₂
      exact ha₂.2 ha₁
    · exact hX (hf₁X.trans hf₂X.symm)
  let toClass : (ℱ 0 → Bool) → pOmegaIsoClass hR u := fun f ↦ ⟨extU f, hextU_mem f⟩
  have htoClass_inj : Function.Injective toClass :=
    fun f₁ f₂ h ↦ hextU_inj (congrArg Subtype.val h)
  have hpow_eq : #(ℱ 0 → Bool) = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ lam) := by
    rw [Cardinal.mk_arrow, hℱ_card 0]
    simp
  rw [← hpow_eq]
  exact Cardinal.mk_le_of_injective htoClass_inj

/-- Proposition 2.17 (`prop:3.4.6`): if every witness set `ballIsoWitnesses hR u n` is infinite
and `m` achieves its minimum cardinality, then
`#(pOmegaIsoClass hR u) = 2 ^ (2 ^ #(ballIsoWitnesses hR u m))`. -/
theorem prop_3_4_6 {A : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) (u : Ultrafilter A)
    (hinf : ∀ n : ℕ, ℵ₀ ≤ #(ballIsoWitnesses hR u n))
    (m : ℕ) (hmin : ∀ n : ℕ, #(ballIsoWitnesses hR u m) ≤ #(ballIsoWitnesses hR u n)) :
    #(pOmegaIsoClass hR u) =
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #(ballIsoWitnesses hR u m)) :=
  le_antisymm (card_pOmegaIsoClass_le hR u m (hinf m))
    (le_card_pOmegaIsoClass hR u m (hinf m) hmin)

/-- Infimum formulation of Proposition 2.17 (`prop:3.4.6`):
`#(pOmegaIsoClass hR u) = 2 ^ (2 ^ ⨅ n : ℕ, #(ballIsoWitnesses hR u n))`. -/
theorem prop_3_4_6_iInf {A : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) (u : Ultrafilter A)
    (hinf : ∀ n : ℕ, ℵ₀ ≤ #(ballIsoWitnesses hR u n)) :
    #(pOmegaIsoClass hR u) =
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ (⨅ n : ℕ, #(ballIsoWitnesses hR u n))) := by
  obtain ⟨m, hm⟩ := ciInf_mem fun n : ℕ ↦ #(ballIsoWitnesses hR u n)
  dsimp only at hm
  rw [← hm]
  refine prop_3_4_6 hR u hinf m fun n ↦ ?_
  rw [hm]
  exact ciInf_le (OrderBot.bddBelow _) n

end Proposition217

end Papers.arxiv_2502_09451
