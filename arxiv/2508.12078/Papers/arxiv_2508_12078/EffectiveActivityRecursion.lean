module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part I", arXiv:2508.12078 (v1),
   https://arxiv.org/abs/2508.12078v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12078.InterpolatingInteraction

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Correlation Factorization and Effective-Activity Recursion

This module formalizes Section 4.3 of Jan Philipp Neumann, *A Multi-Body Dobrushin--Sokal
Criterion -- Part I* (`arXiv:2508.12078v1`): the factorization of multi-site correlations into
ordered single-site conditional correlations, the multi-body
effective-activity recursion, its explicit-excision
reformulation, and a `Fin 2` counterexample documenting the proof-step gap at line 468.

## Main declarations

- `strictPrefix`: ordered strict prefix $\{y' \in Y \mid y' \prec y\}$.
- `correlation_factorisation`, `correlation_factorisation_of_nonempty`: factorization
  $R(Y, \Lambda) = \prod_{y \in Y} R(y, \Lambda \mid \{y' \in Y \mid y' \prec y\})$.
- `effectiveActivity_recursion`, `effectiveActivity_interp_excised`: multi-body recursion for
  $\widehat{z}(x, \Lambda)$ and its excised form.
- `step3_proof_step_counterexample`: `Fin 2` witness showing that the proof step asserting
  $Z_X(\Lambda) \neq 0$ for all $X \in \mathbf{E}$ fails at $X = \{x\}$, whereas
  `effectiveActivity_recursion` holds unconditionally.

## Source correspondence

- `multibody-dobrushin-i-arxiv.tex` (`arXiv:2508.12078v1`):
  - Section 4.3 (lines 425–496): `correlation_factorisation`, `effectiveActivity_recursion` and
    `effectiveActivity_interp_excised`.

## Formalization Notes

- Proof of `\label{prop:step-3-factorisation}` (Section 4.3, line 468, `arXiv:2508.12078v1`):
  the proof invokes $x' = \min_\preceq(X')$ to deduce $Z_X(\Lambda) \neq 0$ for every
  $X \in \mathbf{E}$, which does not apply when $X = \{x\}$ ($X' = \varnothing$). Under a total
  order placing $\{0, 1\} \prec \{0\}$, $Z_{\{0\}}(\Lambda) = 0$ can occur while all hypotheses of
  `\label{prop:step-3-factorisation}` hold (`step3_proof_step_counterexample`). The proposition
  statement itself holds unconditionally (`effectiveActivity_recursion`), because the telescoping
  expansion of $Z(\Lambda \mid \{x\}) / Z(\Lambda)$ only involves bonds $X \neq \{x\}$.
-/

public section

open Finset

namespace Papers.arxiv_2508_12078

section EffectiveActivityRecursion

variable {𝕏 : Type*}

/-- Strict prefix $\{y' \in Y \mid y' \prec y\}$ of an element $y$ in a finite configuration $Y$
equipped with a total order `ordY`. -/
noncomputable def strictPrefix (Y : Finset 𝕏) (ordY : LinearOrder {y : 𝕏 // y ∈ Y})
    (y : {y : 𝕏 // y ∈ Y}) : Finset 𝕏 := by
  classical
  exact (Y.attach.filter fun y' ↦ ordY.lt y' y).image Subtype.val

/-- Membership characterization for `strictPrefix`. -/
theorem mem_strictPrefix {Y : Finset 𝕏} (ordY : LinearOrder {y : 𝕏 // y ∈ Y})
    (y : {y : 𝕏 // y ∈ Y}) (z : 𝕏) :
    z ∈ strictPrefix Y ordY y ↔ ∃ hz : z ∈ Y, ordY.lt ⟨z, hz⟩ y := by
  classical
  unfold strictPrefix
  simp

/-- Every element of `strictPrefix Y ordY y` belongs to `Y`. -/
theorem strictPrefix_subset {Y : Finset 𝕏} (ordY : LinearOrder {y : 𝕏 // y ∈ Y})
    (y : {y : 𝕏 // y ∈ Y}) :
    strictPrefix Y ordY y ⊆ Y := by
  intro z hz
  exact ((mem_strictPrefix ordY y z).mp hz).1

/-- No element lies in its own strict prefix. -/
theorem notMem_strictPrefix_self {Y : Finset 𝕏}
    (ordY : LinearOrder {y : 𝕏 // y ∈ Y}) (y : {y : 𝕏 // y ∈ Y}) :
    y.1 ∉ strictPrefix Y ordY y := by
  intro hy
  obtain ⟨_, hlt⟩ := (mem_strictPrefix ordY y y.1).mp hy
  exact (ordY.lt_iff_le_not_ge y y).mp hlt |>.2 (ordY.le_refl y)

/-- **Correlation factorization lemma**: for any finite
configuration $Y \Subset \mathbb{X}$ equipped with a total order `ordY`, provided $Z(\Lambda) \neq
0$ and $Z(\Lambda \mid \{y' \in Y \mid y' \prec y\}) \neq 0$ for all $y \in Y$,
$R(Y, \Lambda) = \prod_{y \in Y} R(y, \Lambda \mid \{y' \in Y \mid y' \prec y\})$. -/
theorem correlation_factorisation (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    (Y Λ : Finset 𝕏) (ordY : LinearOrder {y : 𝕏 // y ∈ Y})
    (hZ : partitionFunction z W Λ ≠ 0)
    (hY : ∀ y : {y : 𝕏 // y ∈ Y}, condPartitionFunction z W Λ (strictPrefix Y ordY y) ≠ 0) :
    correlation z W Y Λ ∅ =
      ∏ y ∈ Y.attach, correlation z W {y.1} Λ (strictPrefix Y ordY y) := by
  classical
  have : IsTrans _ ordY.le := ⟨fun _ _ _ ↦ ordY.le_trans _ _ _⟩
  have : Std.Antisymm ordY.le := ⟨fun _ _ ↦ ordY.le_antisymm _ _⟩
  have : Std.Total ordY.le := ⟨fun _ _ ↦ ordY.le_total _ _⟩
  have hlt_of_le_ne : ∀ a b, ordY.le a b → a ≠ b → ordY.lt a b := fun a b hle hne ↦
    (ordY.lt_iff_le_not_ge a b).mpr ⟨hle, fun hge ↦ hne (ordY.le_antisymm a b hle hge)⟩
  have hle_of_lt : ∀ a b, ordY.lt a b → ordY.le a b := fun a b hlt ↦
    ((ordY.lt_iff_le_not_ge a b).mp hlt).1
  have hnot_lt_of_ge : ∀ a b, ordY.le b a → ¬ ordY.lt a b := fun a b hge hlt ↦
    ((ordY.lt_iff_le_not_ge a b).mp hlt).2 hge
  let L : List {y : 𝕏 // y ∈ Y} := Y.attach.sort ordY.le
  have hmemL : ∀ y, y ∈ L := fun y ↦ (Finset.mem_sort ordY.le).mpr (Finset.mem_attach Y y)
  have hnd : L.Nodup := Y.attach.sort_nodup ordY.le
  have hpw : L.Pairwise (fun a b ↦ ordY.lt a b) := by
    have hle := Finset.pairwise_sort Y.attach ordY.le
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    have hne : L[i] ≠ L[j] := fun hEq ↦ Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).mp hEq)
    exact hlt_of_le_ne _ _ (hle i j hi hj hij) hne
  let pref : ℕ → Finset 𝕏 := fun k ↦ ((L.take k).map Subtype.val).toFinset
  have hpref_eq : ∀ (k : ℕ) (hk : k < L.length), pref k = strictPrefix Y ordY L[k] := by
    intro k hk
    ext a
    simp only [pref, List.mem_toFinset, List.mem_map, mem_strictPrefix]
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨j, hj, hy'eq⟩ := List.mem_iff_getElem.mp hy'
      have hjk : j < k := by
        rw [List.length_take] at hj
        exact lt_of_lt_of_le hj (Nat.min_le_left k L.length)
      have hjL : j < L.length := lt_trans hjk hk
      have hget : L[j] = y' := by
        rw [← hy'eq, List.getElem_take]
      refine ⟨y'.2, ?_⟩
      rw [← hget]
      exact (List.pairwise_iff_getElem.mp hpw) j k hjL hk hjk
    · rintro ⟨haY, hlt⟩
      let y' : {y : 𝕏 // y ∈ Y} := ⟨a, haY⟩
      obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp (hmemL y')
      have hlt' : ordY.lt L[j] L[k] := by
        rw [hEq]
        exact hlt
      have hjk : j < k := by
        by_contra hge
        rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt'' | rfl
        · exact hnot_lt_of_ge _ _ (hle_of_lt _ _
            ((List.pairwise_iff_getElem.mp hpw) k j hk hj hlt'')) hlt'
        · exact hnot_lt_of_ge _ _ (ordY.le_refl _) hlt'
      refine ⟨y', ?_, rfl⟩
      rw [List.mem_iff_getElem]
      refine ⟨j, by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hjk, hj⟩, ?_⟩
      rw [List.getElem_take, hEq]
  have hpref_succ : ∀ (k : ℕ) (hk : k < L.length), pref (k + 1) = insert L[k].1 (pref k) := by
    intro k hk
    ext a
    simp only [pref, List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton,
      List.toFinset_append, List.mem_toFinset, List.mem_singleton, Finset.mem_union,
      Finset.mem_insert]
    tauto
  have hpref_full : pref L.length = Y := by
    ext a
    simp only [pref, List.take_length, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨y', _, rfl⟩
      exact y'.2
    · intro ha
      exact ⟨⟨a, ha⟩, hmemL ⟨a, ha⟩, rfl⟩
  let fac : {y : 𝕏 // y ∈ Y} → ℂ := fun y ↦ correlation z W {y.1} Λ (strictPrefix Y ordY y)
  have hind : ∀ k ≤ L.length,
      monomialWeight z (pref k) * boltzmannFactor W (pref k) *
          (condPartitionFunction z W Λ (pref k) / partitionFunction z W Λ) =
        ((L.take k).map fac).prod := by
    intro k hk
    induction k with
    | zero =>
      simp [pref, div_self hZ]
    | succ k ih =>
      have hklt : k < L.length := Nat.lt_of_succ_le hk
      rw [List.take_succ_eq_append_getElem hklt, List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton, ← ih (Nat.le_of_lt hklt)]
      have hnotmem : L[k].1 ∉ pref k := by
        rw [hpref_eq k hklt]
        exact notMem_strictPrefix_self ordY L[k]
      have hdisj : Disjoint ({L[k].1} : Finset 𝕏) (pref k) :=
        Finset.disjoint_singleton_left.mpr hnotmem
      have hZk : condPartitionFunction z W Λ (pref k) ≠ 0 := by
        rw [hpref_eq k hklt]
        exact hY L[k]
      rw [hpref_succ k hklt, monomialWeight_insert z hnotmem, ← Finset.singleton_union,
        boltzmannFactor_union W hdisj, condBoltzmannFactor_singleton, Finset.singleton_union]
      dsimp only [fac]
      rw [← hpref_eq k hklt, ← effectiveActivity_def, effectiveActivity_eq_mul_div]
      field_simp [hZ, hZk]
  have hfull := hind L.length le_rfl
  rw [hpref_full, List.take_length] at hfull
  rw [correlation_eq_mul_div, condBoltzmannFactor_empty_boundary, Finset.union_empty,
    condPartitionFunction_empty_boundary, hfull]
  change (L.map fac).prod = ∏ y ∈ Y.attach, fac y
  rw [← Finset.prod_map_toList]
  have hperm : L.Perm Y.attach.toList := by
    refine (List.perm_ext_iff_of_nodup hnd Y.attach.nodup_toList).mpr fun y ↦ ?_
    simp [hmemL]
  exact (hperm.map fac).prod_eq

/-- For nonempty $Y$, the hypothesis $Z(\Lambda) \neq 0$ in `correlation_factorisation` is
automatic from the minimal element of $Y$. -/
theorem correlation_factorisation_of_nonempty (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {Y : Finset 𝕏} (Λ : Finset 𝕏) (ordY : LinearOrder {y : 𝕏 // y ∈ Y})
    (hYne : Y.Nonempty)
    (hY : ∀ y : {y : 𝕏 // y ∈ Y}, condPartitionFunction z W Λ (strictPrefix Y ordY y) ≠ 0) :
    correlation z W Y Λ ∅ =
      ∏ y ∈ Y.attach, correlation z W {y.1} Λ (strictPrefix Y ordY y) := by
  let _ := ordY
  have hne : Y.attach.Nonempty := Finset.attach_nonempty_iff.mpr hYne
  let ymin : {y : 𝕏 // y ∈ Y} := Y.attach.min' hne
  have hmin_pref : strictPrefix Y ordY ymin = ∅ := by
    ext a
    simp only [mem_strictPrefix, Finset.notMem_empty, iff_false, not_exists]
    intro ha hlt
    exact not_lt_of_ge (Finset.min'_le Y.attach ⟨a, ha⟩ (Finset.mem_attach Y ⟨a, ha⟩)) hlt
  have hZ : partitionFunction z W Λ ≠ 0 := by
    have h := hY ymin
    rwa [hmin_pref, condPartitionFunction_empty_boundary] at h
  exact correlation_factorisation z W Y Λ ordY hZ hY

/-- **Step 3 effective-activity recursion**: for
$x \notin \Lambda$, a total order `ord` on $\mathbf{F}(x)$, and total orders `ordX` on each
$X' = X \setminus \{x\}$, suppose $Z(\Lambda) \neq 0$ and, unless $z(x)\,W(\{x\}) = 0$, for every
$X \in \mathbf{E}(x, \Lambda)$ and $x' \in X'$ both
$Z_X(\Lambda \setminus \{x'\} \mid X'_{\prec x'}) \neq 0$ and
$\widehat{z}_X(x', \Lambda \setminus \{x'\} \mid X'_{\prec x'}) \neq -1$. Then
$$\widehat{z}(x, \Lambda) = z(x) \prod_{X \in \mathbf{F}(x) : X' \subseteq \Lambda}
\left(1 + (W(X) - 1) \prod_{x' \in X'}
\frac{\widehat{z}_X(x', \Lambda \setminus \{x'\} \mid X'_{\prec x'})}
{1 + \widehat{z}_X(x', \Lambda \setminus \{x'\} \mid X'_{\prec x'})}\right).$$
Unlike the proof sketch at line 468 of the source, this proof requires no non-vanishing assumption
on $Z_{\{x\}}(\Lambda)$. -/
theorem effectiveActivity_recursion [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} (ord : LinearOrder {S : Finset 𝕏 // x ∈ S})
    (ordX : ∀ X : {S : Finset 𝕏 // x ∈ S}, LinearOrder {y : 𝕏 // y ∈ X.1.erase x})
    {Λ : Finset 𝕏} (hx : x ∉ Λ)
    (hZ : partitionFunction z W Λ ≠ 0)
    (hcond : z x * W {x} ≠ 0 →
      ∀ X ∈ relevantBonds W x Λ, ∀ x' : {y : 𝕏 // y ∈ X.1.erase x},
        condPartitionFunction z (interpInteraction W x ord X) (Λ.erase x'.1)
            (strictPrefix (X.1.erase x) (ordX X) x') ≠ 0 ∧
          effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
            (strictPrefix (X.1.erase x) (ordX X) x') ≠ -1) :
    effectiveActivity z W x Λ ∅ =
      z x *
        ∏ X ∈ volumeBonds x Λ,
          (1 + (W X.1 - 1) *
            ∏ x' ∈ (X.1.erase x).attach,
              (effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                (strictPrefix (X.1.erase x) (ordX X) x') /
              (1 + effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                (strictPrefix (X.1.erase x) (ordX X) x')))) := by
  let x0 : {S : Finset 𝕏 // x ∈ S} := ⟨{x}, Finset.mem_singleton_self x⟩
  have hsplit_RHS :
      z x *
          ∏ X ∈ volumeBonds x Λ,
            (1 + (W X.1 - 1) *
              ∏ x' ∈ (X.1.erase x).attach,
                (effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                  (strictPrefix (X.1.erase x) (ordX X) x') /
                (1 + effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                  (strictPrefix (X.1.erase x) (ordX X) x')))) =
        z x * W {x} *
          ∏ X ∈ (volumeBonds x Λ).erase x0,
            (1 + (W X.1 - 1) *
              ∏ x' ∈ (X.1.erase x).attach,
                (effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                  (strictPrefix (X.1.erase x) (ordX X) x') /
                (1 + effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
                  (strictPrefix (X.1.erase x) (ordX X) x')))) := by
    rw [← Finset.mul_prod_erase (volumeBonds x Λ) _ (singleton_mem_volumeBonds x Λ), mul_assoc]
    congr 1
    have hemp : x0.1.erase x = ∅ := by simp [x0]
    have hprod1 :
        ∏ x' ∈ (x0.1.erase x).attach,
          (effectiveActivity z (interpInteraction W x ord x0) x'.1 (Λ.erase x'.1)
            (strictPrefix (x0.1.erase x) (ordX x0) x') /
          (1 + effectiveActivity z (interpInteraction W x ord x0) x'.1 (Λ.erase x'.1)
            (strictPrefix (x0.1.erase x) (ordX x0) x'))) = 1 := by
      refine Finset.prod_eq_one fun x' _ ↦ ?_
      have hx' : x'.1 ∈ (∅ : Finset 𝕏) := hemp ▸ x'.2
      exact (Finset.notMem_empty _ hx').elim
    rw [hprod1]
    simp [x0]
  rw [hsplit_RHS]
  by_cases h0 : z x * W {x} = 0
  · rw [effectiveActivity_eq_mul_div, condInteraction_empty, h0, zero_mul, zero_mul]
  · have hstep_nonneg : ∀ X ∈ (relevantBonds W x Λ).erase x0,
        ∀ x' : {y : 𝕏 // y ∈ X.1.erase x},
          condPartitionFunction z (interpInteraction W x ord X) Λ
              (strictPrefix (X.1.erase x) (ordX X) x') ≠ 0 ∧
            correlation z (interpInteraction W x ord X) {x'.1} Λ
              (strictPrefix (X.1.erase x) (ordX X) x') =
            effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
              (strictPrefix (X.1.erase x) (ordX X) x') /
            (1 + effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
              (strictPrefix (X.1.erase x) (ordX X) x')) := by
      intro X hX x'
      have hXrel : X ∈ relevantBonds W x Λ := Finset.mem_of_mem_erase hX
      have hXΛ : X.1.erase x ⊆ Λ := (mem_relevantBonds.mp hXrel).2
      have hx'Λ : x'.1 ∈ Λ := hXΛ x'.2
      obtain ⟨hZ', hzhat'⟩ := hcond h0 X hXrel x'
      have h1ne : 1 + effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
          (strictPrefix (X.1.erase x) (ordX X) x') ≠ 0 :=
        fun hsum ↦ hzhat' (eq_neg_of_add_eq_zero_right hsum)
      have hins : insert x'.1 (Λ.erase x'.1) = Λ := Finset.insert_erase hx'Λ
      constructor
      · rw [← hins, condPartitionFunction_insert_eq_mul_one_add _ _ _
          (Finset.notMem_erase x'.1 Λ) hZ']
        exact mul_ne_zero hZ' h1ne
      · conv_lhs => rw [← hins]
        exact correlation_singleton_insert z (interpInteraction W x ord X)
          (strictPrefix (X.1.erase x) (ordX X) x') (Finset.notMem_erase x'.1 Λ) hZ' hzhat'
    have hZX : ∀ X ∈ (relevantBonds W x Λ).erase x0,
        partitionFunction z (interpInteraction W x ord X) Λ ≠ 0 := by
      intro X hX
      have hXne : X.1 ≠ {x} := fun hEq ↦ (Finset.mem_erase.mp hX).1 (Subtype.ext hEq)
      have hX'ne : (X.1.erase x).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have := Finset.insert_erase X.2
        rw [hemp] at this
        exact hXne this.symm
      let _ := ordX X
      have hatt : (X.1.erase x).attach.Nonempty := Finset.attach_nonempty_iff.mpr hX'ne
      let xmin := (X.1.erase x).attach.min' hatt
      have hmin_pref : strictPrefix (X.1.erase x) (ordX X) xmin = ∅ := by
        ext a
        simp only [mem_strictPrefix, Finset.notMem_empty, iff_false, not_exists]
        intro ha hlt
        exact not_lt_of_ge
          (Finset.min'_le _ (⟨a, ha⟩ : {y : 𝕏 // y ∈ X.1.erase x})
            (Finset.mem_attach _ ⟨a, ha⟩)) hlt
      have h := (hstep_nonneg X hX xmin).1
      rwa [hmin_pref, condPartitionFunction_empty_boundary] at h
    rw [effectiveActivity_eq_mul_prod_step2 z W ord hx hZ (fun _ ↦ hZX)]
    congr 1
    refine Finset.prod_congr rfl fun X hXv ↦ ?_
    by_cases hW1 : W X.1 = 1
    · simp [hW1]
    · have hXrel : X ∈ (relevantBonds W x Λ).erase x0 := by
        rw [Finset.mem_erase, mem_relevantBonds]
        exact ⟨(Finset.mem_erase.mp hXv).1, hW1, mem_volumeBonds.mp (Finset.mem_erase.mp hXv).2⟩
      rw [correlation_factorisation z (interpInteraction W x ord X) (X.1.erase x) Λ (ordX X)
        (hZX X hXrel) (fun x' ↦ (hstep_nonneg X hXrel x').1)]
      congr 2
      refine Finset.prod_congr rfl fun x' _ ↦ (hstep_nonneg X hXrel x').2

/-- Explicit-excision reformulation of `effectiveActivity_recursion` (matching the end of the proof
of `\label{prop:step-3-factorisation}`): each recursive effective activity equals the unconditional
effective activity for the conditioned interaction $W_X(\cdot \mid X'_{\prec x'})$ over the excised
volume $\Lambda \setminus (\{x'\} \cup X'_{\prec x'})$. -/
theorem effectiveActivity_interp_excised [DecidableEq 𝕏] (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ)
    {x : 𝕏} (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (X : {S : Finset 𝕏 // x ∈ S})
    (ordX' : LinearOrder {y : 𝕏 // y ∈ X.1.erase x}) (Λ : Finset 𝕏)
    (x' : {y : 𝕏 // y ∈ X.1.erase x}) :
    effectiveActivity z (interpInteraction W x ord X) x'.1 (Λ.erase x'.1)
        (strictPrefix (X.1.erase x) ordX' x') =
      effectiveActivity z
        (condInteraction (interpInteraction W x ord X) (strictPrefix (X.1.erase x) ordX' x'))
        x'.1 (Λ \ insert x'.1 (strictPrefix (X.1.erase x) ordX' x')) ∅ := by
  rw [effectiveActivity_sdiff_boundary, effectiveActivity_eq_condInteraction]
  congr 1
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
  tauto

/-- Counterexample on `Fin 2` to the proof step at line 468 of `arXiv:2508.12078v1` (proof of
`\label{prop:step-3-factorisation}`): for $x = 0$, $\Lambda = \{1\}$, $z \equiv 1$,
$W(\{0\}) = 2$, $W(\{1\}) = 1$, $W(\{0, 1\}) = -1$, and a total order on $\mathbf{F}(0)$ with
$\{0, 1\} \prec \{0\}$, all hypotheses of `\label{prop:step-3-factorisation}` hold, yet
$Z_{\{0\}}(\Lambda) = 0$. -/
theorem step3_proof_step_counterexample :
    ∃ (z : Fin 2 → ℂ) (W : Finset (Fin 2) → ℂ)
      (ord : LinearOrder {S : Finset (Fin 2) // (0 : Fin 2) ∈ S})
      (ordX : ∀ X : {S : Finset (Fin 2) // (0 : Fin 2) ∈ S},
        LinearOrder {y : Fin 2 // y ∈ X.1.erase 0})
      (Λ : Finset (Fin 2)),
      (0 : Fin 2) ∉ Λ ∧
      partitionFunction z W Λ ≠ 0 ∧
      z 0 * W {0} ≠ 0 ∧
      (∀ X ∈ relevantBonds W 0 Λ, ∀ x' : {y : Fin 2 // y ∈ X.1.erase 0},
        condPartitionFunction z (interpInteraction W 0 ord X) (Λ.erase x'.1)
            (strictPrefix (X.1.erase 0) (ordX X) x') ≠ 0 ∧
          effectiveActivity z (interpInteraction W 0 ord X) x'.1 (Λ.erase x'.1)
            (strictPrefix (X.1.erase 0) (ordX X) x') ≠ -1) ∧
      (⟨{0}, Finset.mem_singleton_self 0⟩ : {S : Finset (Fin 2) // (0 : Fin 2) ∈ S}) ∈
        relevantBonds W 0 Λ ∧
      partitionFunction z
        (interpInteraction W 0 ord ⟨{0}, Finset.mem_singleton_self 0⟩) Λ = 0 := by
  let z : Fin 2 → ℂ := fun _ ↦ 1
  let W : Finset (Fin 2) → ℂ := fun S ↦
    if S = {0} then 2 else if S = {0, 1} then -1 else 1
  have h10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  have h101 : ({1} : Finset (Fin 2)) ≠ {0, 1} := by decide
  have h010 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
  let ord : LinearOrder {S : Finset (Fin 2) // (0 : Fin 2) ∈ S} :=
    LinearOrder.lift' (fun X : {S : Finset (Fin 2) // (0 : Fin 2) ∈ S} ↦ 2 - #X.1) <| by
      intro a b hEq
      dsimp only at hEq
      apply Subtype.ext
      ext i
      have hcard : #a.1 = #b.1 := by
        have ha : #a.1 ≤ 2 := Finset.card_le_univ a.1
        have hb : #b.1 ≤ 2 := Finset.card_le_univ b.1
        omega
      fin_cases i
      · exact ⟨fun _ ↦ b.2, fun _ ↦ a.2⟩
      · have hiff : ∀ S : Finset (Fin 2), (0 : Fin 2) ∈ S → ((1 : Fin 2) ∈ S ↔ #S = 2) := by
          intro S h0S
          constructor
          · intro h1S
            have huniv : S = Finset.univ := by
              ext k
              fin_cases k <;> simp [h0S, h1S]
            rw [huniv]
            decide
          · intro hS2
            by_contra h1S
            have hsub : S ⊆ {0} := by
              intro k hk
              fin_cases k
              · simp
              · exact (h1S hk).elim
            have hle := Finset.card_le_card hsub
            simp at hle
            omega
        change (1 : Fin 2) ∈ a.1 ↔ (1 : Fin 2) ∈ b.1
        rw [hiff a.1 a.2, hiff b.1 b.2, hcard]
  let ordX : ∀ X : {S : Finset (Fin 2) // (0 : Fin 2) ∈ S},
      LinearOrder {y : Fin 2 // y ∈ X.1.erase 0} := fun _ ↦ inferInstance
  let Λ : Finset (Fin 2) := {1}
  refine ⟨z, W, ord, ordX, Λ, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · have hp : Λ.powerset = {∅, {1}} := by decide
    have hZ : partitionFunction z W Λ = 2 := by
      rw [partitionFunction_def, hp, Finset.sum_pair (Finset.singleton_ne_empty (1 : Fin 2)).symm]
      have hW1 : W {1} = 1 := by simp [W, h10, h101]
      simp [z, hW1]
      norm_num
    rw [hZ]
    norm_num
  · have hW0 : W {0} = 2 := by simp [W]
    simp [z, hW0]
  · intro X hX x'
    let _ := ord
    have hXΛ : X.1.erase 0 ⊆ {1} := (mem_relevantBonds.mp hX).2
    have hx'1 : x'.1 = 1 := Finset.mem_singleton.mp (hXΛ x'.2)
    have hX01 : X.1 = {0, 1} := by
      ext k
      fin_cases k
      · simp [X.2]
      · change (1 : Fin 2) ∈ X.1 ↔ (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))
        have hx'mem : (1 : Fin 2) ∈ X.1 := hx'1 ▸ Finset.mem_of_mem_erase x'.2
        simp [hx'mem]
    have herase : Λ.erase x'.1 = ∅ := by
      rw [hx'1]
      decide
    have hpref : strictPrefix (X.1.erase 0) (ordX X) x' = ∅ := by
      ext a
      simp only [mem_strictPrefix, Finset.notMem_empty, iff_false, not_exists]
      intro ha hlt
      have ha1 : a = 1 := Finset.mem_singleton.mp (hXΛ ha)
      have hEq : (⟨a, ha⟩ : {y : Fin 2 // y ∈ X.1.erase 0}) = x' :=
        Subtype.ext (ha1.trans hx'1.symm)
      rw [hEq] at hlt
      exact lt_irrefl _ hlt
    rw [herase, hpref, condPartitionFunction_empty, effectiveActivity_empty, condInteraction_empty]
    refine ⟨one_ne_zero, ?_⟩
    have hnotlt : ¬ ord.lt ⟨insert 0 {1}, Finset.mem_insert_self 0 {1}⟩ X := by
      have hEq : (⟨insert (0 : Fin 2) {1}, Finset.mem_insert_self 0 {1}⟩ :
          {S : Finset (Fin 2) // (0 : Fin 2) ∈ S}) = X := Subtype.ext hX01.symm
      rw [hEq]
      intro hlt
      exact ((ord.lt_iff_le_not_ge X X).mp hlt).2 (ord.le_refl X)
    have hWx1 : interpInteraction W 0 ord X {1} = 1 := by
      rw [interpInteraction_of_notMem_ge W ord X (by decide) hnotlt]
      simp [W, h10, h101]
    rw [hx'1, hWx1]
    norm_num [z]
  · rw [mem_relevantBonds]
    exact ⟨by norm_num [W], by simp [Λ]⟩
  · have hp : Λ.powerset = {∅, {1}} := by decide
    rw [partitionFunction_def, hp, Finset.sum_pair (Finset.singleton_ne_empty (1 : Fin 2)).symm]
    have hlt : ord.lt ⟨insert (0 : Fin 2) {1}, Finset.mem_insert_self 0 {1}⟩
        ⟨{0}, Finset.mem_singleton_self 0⟩ := by
      change 2 - #(insert (0 : Fin 2) {1}) < 2 - #({0} : Finset (Fin 2))
      decide
    have hW1 : interpInteraction W 0 ord ⟨{0}, Finset.mem_singleton_self 0⟩ {1} = -1 := by
      rw [interpInteraction_of_notMem_lt W ord _ (by decide) hlt]
      have h1 : W {1} = 1 := by simp [W, h10, h101]
      have h01 : W (insert (0 : Fin 2) {1}) = -1 := by simp [W, h010]
      rw [h1, h01, one_mul]
    simp [z, hW1]

end EffectiveActivityRecursion

end Papers.arxiv_2508_12078
