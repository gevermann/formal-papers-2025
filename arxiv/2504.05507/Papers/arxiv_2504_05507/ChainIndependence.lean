module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dale R. Worley, "On the structure of
   modular lattices -- Axioms for gluing", arXiv:2504.05507 (v1),
   https://arxiv.org/abs/2504.05507v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05507.AxiomSystems

import Mathlib.Data.Set.Card

/-!
# Chain Independence, Cover-Extended Maps, and Cover-Closure Lemmas

This module formalizes the Section 4 chain-independence results, the construction and basic
properties of the extended connection maps `phiFromOmega`, and the finite-lattice cover-closure
lemmas for down-sets and up-sets from Dale R. Worley's *On the structure of modular lattices --
Axioms for gluing* (`arXiv:2504.05507v1`):

- **Chain independence (`lem:chain-indep-meet`, `lem:chain-indep-join`)**: evaluation of cover
  maps along saturated chains between fixed endpoints `a` and `b` depends only on `a` and `b`
  under `(PS6⁻∧)` or `(PS6⁻∨)` whenever the interval `Set.Icc a b` is finite (in particular, in
  any `IsLffc` lattice).
- **Cover-extended connections (`def:phi-from-omega`, `lem:phi-from-omega`, `lem:phi-concat`)**:
  the map `phiFromOmega ω h1 h6 hxy` for `x ≤ y`, its chain-evaluation characterization, one-step
  and reflexivity simplifications, partial-lattice-isomorphism property under `(PS3⁻)`,
  concatenation law `phiFromOmega_trans`, and order-dual transport `phiFromOmega_dual`.
- **Cover-closure lemmas (`lem:join-from-cover`, `lem:meet-from-cover`)**: closure of down-sets
  under binary joins from cover diamonds `a ⊓ b ⋖ a, b` and dually of up-sets under binary meets
  from cover diamonds `a, b ⋖ a ⊔ b` in finite lattices.

## Main declarations

- `Papers.arxiv_2504_05507.chainEvalBetween_eq_of_ps6MinusMeet`,
  `Papers.arxiv_2504_05507.IsLffc.chainEvalBetween_eq_of_ps6MinusMeet`
- `Papers.arxiv_2504_05507.chainEvalBetween_eq_of_ps6MinusJoin`,
  `Papers.arxiv_2504_05507.IsLffc.chainEvalBetween_eq_of_ps6MinusJoin`
- `Papers.arxiv_2504_05507.chainEvalBetween_eq_of_ps6Minus`,
  `Papers.arxiv_2504_05507.IsLffc.chainEvalBetween_eq_of_ps6Minus`
- `Papers.arxiv_2504_05507.phiFromOmega`,
  `Papers.arxiv_2504_05507.phiFromOmega_eq_chainEvalBetween`,
  `Papers.arxiv_2504_05507.phiFromOmega_of_covBy`,
  `Papers.arxiv_2504_05507.phiFromOmega_refl`,
  `Papers.arxiv_2504_05507.isPartialLatticeIso_phiFromOmega`,
  `Papers.arxiv_2504_05507.phiFromOmega_trans`,
  `Papers.arxiv_2504_05507.phiFromOmega_dual`,
  `Papers.arxiv_2504_05507.phiFromOmega_omegaDual`
- `Papers.arxiv_2504_05507.sup_mem_of_isLowerSet_of_inf_covBy`,
  `Papers.arxiv_2504_05507.inf_mem_of_isUpperSet_of_covBy_sup`

## Source correspondence

- `glue-axioms.v1.tex` (`arXiv:2504.05507v1`):
  - Section 4:
    `chainEvalBetween_eq_of_ps6MinusMeet`, `chainEvalBetween_eq_of_ps6MinusJoin`, and their
    `IsLffc` corollaries.
  - Section 4: `phiFromOmega`, `phiFromOmega_eq_chainEvalBetween`,
    `phiFromOmega_of_covBy`, `phiFromOmega_refl`, `isPartialLatticeIso_phiFromOmega`,
    `phiFromOmega_trans`.
  - Section 4:
    `sup_mem_of_isLowerSet_of_inf_covBy`, `inf_mem_of_isUpperSet_of_covBy_sup`.

## Formalization Notes

In `arXiv:2504.05507v1`, Lemmas 4.4 and 4.5, Definition 4.6, and Lemma 4.8 omit local finiteness
(`\ref{PS1-}` / interval finiteness of `[a, b]`),
which is required for well-founded induction on intervals ordered by inclusion and for the
existence of saturated chains between comparable elements. Here Lemmas 4.4 and 4.5 are proved
under `(Set.Icc a b).Finite` (with `IsLffc S` corollaries), and Definition 4.6 and Lemma 4.8
explicitly assume `IsLffc S`.
-/

public section

namespace Papers.arxiv_2504_05507

universe u v w

/-! ### Private Helpers -/

private theorem satChain_head_le_last {S : Type*} [Preorder S] (s : SatChain S) :
    s.head ≤ s.last := by
  induction s using RelSeries.inductionOn' with
  | singleton x => rw [RelSeries.head_singleton, RelSeries.last_singleton]
  | snoc s x hx ih => rw [RelSeries.head_snoc, RelSeries.last_snoc]; exact ih.trans hx.le

private theorem covBy_inf_eq_left_of_ne {S : Type*} [Lattice S] {a x y : S}
    (hx : a ⋖ x) (hy : a ⋖ y) (hne : x ≠ y) : x ⊓ y = a := by
  rcases hx.eq_or_eq (le_inf hx.le hy.le) inf_le_left with h | h
  · exact h
  · have hxy : x ≤ y := h ▸ inf_le_right
    rcases hy.eq_or_eq hx.le hxy with hxa | rfl
    · exact absurd hxa.symm hx.ne
    · exact absurd rfl hne

private theorem pequivCast_left_trans {A A' : Type u} {B : Type v} {C : Type w}
    (hA : A = A') (f : A ≃. B) (g : B ≃. C) :
    (pequivCast hA rfl f).trans g = pequivCast hA rfl (f.trans g) := by
  subst hA; rfl

private theorem pequivCast_step_left {S : Type*} [Preorder S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) {a a' b : S}
    (ha : a = a') (h : a ⋖ b) (h' : a' ⋖ b) :
    pequivCast (congrArg L ha) rfl (ω h) = ω h' := by
  subst ha; rfl

private theorem exists_covBy_tail_of_lt {S : Type*} [PartialOrder S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (s : SatChain S)
    {a b : S} (hs₁ : s.head = a) (hs₂ : s.last = b) (hab : a < b) :
    ∃ (x₁ : S) (hx₁ : a ⋖ x₁) (t : SatChain S) (ht₁ : t.head = x₁) (ht₂ : t.last = b),
      chainEvalBetween ω s hs₁ hs₂ = (ω hx₁).trans (chainEvalBetween ω t ht₁ ht₂) := by
  subst hs₁ hs₂
  have hpos : 0 < s.length := length_pos_of_lt s hab
  have hne : s.length ≠ 0 := hpos.ne'
  let t := s.tail hne
  have h1 : (⟨0, hpos⟩ : Fin s.length).succ = (1 : Fin (s.length + 1)) := by
    ext; simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ hpos)]
  have hstep : s.head ⋖ t.head := by
    rw [RelSeries.head_tail, ← h1]
    exact s.step ⟨0, hpos⟩
  have hcons : t.cons s.head hstep = s := s.cons_self_tail hne
  refine ⟨t.head, hstep, t, rfl, RelSeries.last_tail s hne, ?_⟩
  have hlast : (t.cons s.head hstep).last = s.last :=
    (RelSeries.last_cons t s.head hstep).trans (RelSeries.last_tail s hne)
  have hev := chainEvalBetween_cons ω t hstep (RelSeries.head_cons t s.head hstep) hlast
  rw [pequivCast_rfl] at hev
  exact (chainEvalBetween_congr_chain ω hcons.symm rfl rfl
    (RelSeries.head_cons t s.head hstep) hlast).trans hev

private theorem exists_covBy_le_of_lt {S : Type*} [PartialOrder S] {a b : S}
    (hfin : (Set.Icc a b).Finite) (hab : a < b) : ∃ x : S, a ⋖ x ∧ x ≤ b := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_satChain_of_le hfin hab.le
  have hpos : 0 < s.length := length_pos_of_lt s (hs₁ ▸ hs₂ ▸ hab)
  have hne : s.length ≠ 0 := hpos.ne'
  let t := s.tail hne
  have h1 : (⟨0, hpos⟩ : Fin s.length).succ = (1 : Fin (s.length + 1)) := by
    ext; simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ hpos)]
  have hstep : s.head ⋖ t.head := by
    rw [RelSeries.head_tail, ← h1]
    exact s.step ⟨0, hpos⟩
  exact ⟨t.head, hs₁ ▸ hstep,
    (satChain_head_le_last t).trans ((RelSeries.last_tail s hne).trans hs₂).le⟩

private theorem icc_ssubset_of_lt_of_le {S : Type*} [PartialOrder S]
    {u u' v' v : S} (hu : u < u') (huv : u' ≤ v') (hv : v' ≤ v) :
    Set.Icc u' v' ⊂ Set.Icc u v := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.Icc_subset_Icc hu.le hv, fun heq ↦ ?_⟩
  have hmem : u ∈ Set.Icc u' v' :=
    heq.symm ▸ (⟨le_rfl, hu.le.trans (huv.trans hv)⟩ : u ∈ Set.Icc u v)
  exact hu.not_ge hmem.1

private theorem icc_ncard_lt_of_lt_of_le {S : Type*} [PartialOrder S]
    {u u' v' v : S} (hfin : (Set.Icc u v).Finite)
    (hu : u < u') (huv : u' ≤ v') (hv : v' ≤ v) :
    (Set.Icc u' v').ncard < (Set.Icc u v).ncard :=
  Set.ncard_lt_ncard (icc_ssubset_of_lt_of_le hu huv hv) hfin

/-! ### Chain Independence (`lem:chain-indep-meet`, `lem:chain-indep-join`) -/

private theorem chainEvalBetween_eq_of_ps6MinusMeet_aux {S : Type*} [Lattice S]
    {L : S → Type*} (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y))
    (h6 : SatisfiesPS6MinusMeet ω) :
    ∀ (n : ℕ) {a b : S}, (Set.Icc a b).Finite →
      (Set.Icc a b).ncard ≤ n →
      ∀ (s t : SatChain S) (hs₁ : s.head = a) (hs₂ : s.last = b)
        (ht₁ : t.head = a) (ht₂ : t.last = b),
        chainEvalBetween ω s hs₁ hs₂ = chainEvalBetween ω t ht₁ ht₂ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hfin hcard s t hs₁ hs₂ ht₁ ht₂
    have hab : a ≤ b := hs₁ ▸ hs₂ ▸ satChain_head_le_last s
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [chainEvalBetween_eq_refl_of_eq ω s hs₁ hs₂,
        chainEvalBetween_eq_refl_of_eq ω t ht₁ ht₂]
    · obtain ⟨x₁, hx₁, s', hs'₁, hs'₂, hs_eq⟩ :=
        exists_covBy_tail_of_lt ω s hs₁ hs₂ hlt
      obtain ⟨y₁, hy₁, t', ht'₁, ht'₂, ht_eq⟩ :=
        exists_covBy_tail_of_lt ω t ht₁ ht₂ hlt
      have hx₁_le : x₁ ≤ b := hs'₁ ▸ hs'₂ ▸ satChain_head_le_last s'
      have hy₁_le : y₁ ≤ b := ht'₁ ▸ ht'₂ ▸ satChain_head_le_last t'
      have hfin_x : (Set.Icc x₁ b).Finite :=
        hfin.subset (Set.Icc_subset_Icc_left hx₁.le)
      have hcard_x : (Set.Icc x₁ b).ncard < n :=
        lt_of_lt_of_le (icc_ncard_lt_of_lt_of_le hfin hx₁.lt hx₁_le le_rfl) hcard
      by_cases hxy : x₁ = y₁
      · subst hxy
        have htail : chainEvalBetween ω s' hs'₁ hs'₂ = chainEvalBetween ω t' ht'₁ ht'₂ :=
          ih _ hcard_x hfin_x le_rfl s' t' hs'₁ hs'₂ ht'₁ ht'₂
        rw [hs_eq, ht_eq, htail]
      · have hinf : x₁ ⊓ y₁ = a := covBy_inf_eq_left_of_ne hx₁ hy₁ hxy
        have hx₁' : x₁ ⊓ y₁ ⋖ x₁ := hinf.symm ▸ hx₁
        have hy₁' : x₁ ⊓ y₁ ⋖ y₁ := hinf.symm ▸ hy₁
        obtain ⟨sx, sy, hsx₁, hsx₂, hsy₁, hsy₂, heq6⟩ :=
          (satisfiesPS6MinusMeet_iff ω).mp h6 hx₁' hy₁'
        have heq6' :
            (ω hx₁).trans (chainEvalBetween ω sx hsx₁ hsx₂) =
              (ω hy₁).trans (chainEvalBetween ω sy hsy₁ hsy₂) := by
          have hcast := congrArg (pequivCast (congrArg L hinf) rfl) heq6
          rw [← pequivCast_left_trans (congrArg L hinf) (ω hx₁') _,
            ← pequivCast_left_trans (congrArg L hinf) (ω hy₁') _,
            pequivCast_step_left ω hinf hx₁' hx₁,
            pequivCast_step_left ω hinf hy₁' hy₁] at hcast
          exact hcast
        have hsup_le : x₁ ⊔ y₁ ≤ b := sup_le hx₁_le hy₁_le
        have hfin_sup : (Set.Icc (x₁ ⊔ y₁) b).Finite :=
          hfin.subset (Set.Icc_subset_Icc_left (hx₁.le.trans le_sup_left))
        obtain ⟨sz, hsz₁, hsz₂⟩ := exists_satChain_of_le hfin_sup hsup_le
        let sx_b := sx.smash sz (hsx₂.trans hsz₁.symm)
        let sy_b := sy.smash sz (hsy₂.trans hsz₁.symm)
        have hsx_b_hd : sx_b.head = x₁ := (RelSeries.head_smash _).trans hsx₁
        have hsx_b_lt : sx_b.last = b := (RelSeries.last_smash _).trans hsz₂
        have hsy_b_hd : sy_b.head = y₁ := (RelSeries.head_smash _).trans hsy₁
        have hsy_b_lt : sy_b.last = b := (RelSeries.last_smash _).trans hsz₂
        have hs_tail : chainEvalBetween ω s' hs'₁ hs'₂ =
            chainEvalBetween ω sx_b hsx_b_hd hsx_b_lt :=
          ih _ hcard_x hfin_x le_rfl s' sx_b hs'₁ hs'₂ hsx_b_hd hsx_b_lt
        have hfin_y : (Set.Icc y₁ b).Finite :=
          hfin.subset (Set.Icc_subset_Icc_left hy₁.le)
        have hcard_y : (Set.Icc y₁ b).ncard < n :=
          lt_of_lt_of_le (icc_ncard_lt_of_lt_of_le hfin hy₁.lt hy₁_le le_rfl) hcard
        have ht_tail : chainEvalBetween ω t' ht'₁ ht'₂ =
            chainEvalBetween ω sy_b hsy_b_hd hsy_b_lt :=
          ih _ hcard_y hfin_y le_rfl t' sy_b ht'₁ ht'₂ hsy_b_hd hsy_b_lt
        have hsx_eval : chainEvalBetween ω sx_b hsx_b_hd hsx_b_lt =
            (chainEvalBetween ω sx hsx₁ hsx₂).trans (chainEvalBetween ω sz hsz₁ hsz₂) :=
          chainEvalBetween_smash_mid ω sx sz hsx₂ hsz₁ hsx_b_hd hsx_b_lt
        have hsy_eval : chainEvalBetween ω sy_b hsy_b_hd hsy_b_lt =
            (chainEvalBetween ω sy hsy₁ hsy₂).trans (chainEvalBetween ω sz hsz₁ hsz₂) :=
          chainEvalBetween_smash_mid ω sy sz hsy₂ hsz₁ hsy_b_hd hsy_b_lt
        rw [hs_eq, ht_eq, hs_tail, ht_tail, hsx_eval, hsy_eval,
          ← PEquiv.trans_assoc, ← PEquiv.trans_assoc, heq6']

/-- Chain independence under `(PS6⁻∧)` (`lem:chain-indep-meet`) on any finite interval
`Set.Icc a b`. -/
theorem chainEvalBetween_eq_of_ps6MinusMeet {S : Type*} [Lattice S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (h6 : SatisfiesPS6MinusMeet ω)
    {a b : S} (hfin : (Set.Icc a b).Finite) (s t : SatChain S)
    (hs₁ : s.head = a) (hs₂ : s.last = b) (ht₁ : t.head = a) (ht₂ : t.last = b) :
    chainEvalBetween ω s hs₁ hs₂ = chainEvalBetween ω t ht₁ ht₂ :=
  chainEvalBetween_eq_of_ps6MinusMeet_aux ω h6 (Set.Icc a b).ncard hfin le_rfl
    s t hs₁ hs₂ ht₁ ht₂

/-- Chain independence under `(PS6⁻∧)` in an `IsLffc` lattice. -/
theorem IsLffc.chainEvalBetween_eq_of_ps6MinusMeet {S : Type*} [Lattice S] {L : S → Type*}
    (h1 : IsLffc S) (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y))
    (h6 : SatisfiesPS6MinusMeet ω) {a b : S} (s t : SatChain S)
    (hs₁ : s.head = a) (hs₂ : s.last = b) (ht₁ : t.head = a) (ht₂ : t.last = b) :
    chainEvalBetween ω s hs₁ hs₂ = chainEvalBetween ω t ht₁ ht₂ :=
  _root_.Papers.arxiv_2504_05507.chainEvalBetween_eq_of_ps6MinusMeet
    ω h6 (h1.icc_finite a b) s t hs₁ hs₂ ht₁ ht₂

/-- Chain independence under `(PS6⁻∨)` (`lem:chain-indep-join`) on any finite interval
`Set.Icc a b`, proved via order duality from `chainEvalBetween_eq_of_ps6MinusMeet`. -/
theorem chainEvalBetween_eq_of_ps6MinusJoin {S : Type*} [Lattice S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (h6 : SatisfiesPS6MinusJoin ω)
    {a b : S} (hfin : (Set.Icc a b).Finite) (s t : SatChain S)
    (hs₁ : s.head = a) (hs₂ : s.last = b) (ht₁ : t.head = a) (ht₂ : t.last = b) :
    chainEvalBetween ω s hs₁ hs₂ = chainEvalBetween ω t ht₁ ht₂ := by
  have hfin_dual : (Set.Icc (OrderDual.toDual b) (OrderDual.toDual a)).Finite := by
    have hsub : Set.Icc (OrderDual.toDual b) (OrderDual.toDual a) =
        OrderDual.ofDual ⁻¹' Set.Icc a b := by
      ext z; simp [Set.mem_Icc]
    rw [hsub]
    exact hfin.preimage OrderDual.ofDual.injective.injOn
  have heq_dual := chainEvalBetween_eq_of_ps6MinusMeet (omegaDual ω) h6.dual hfin_dual
    s.dual t.dual
    ((SatChain.head_dual s).trans (congrArg OrderDual.toDual hs₂))
    ((SatChain.last_dual s).trans (congrArg OrderDual.toDual hs₁))
    ((SatChain.head_dual t).trans (congrArg OrderDual.toDual ht₂))
    ((SatChain.last_dual t).trans (congrArg OrderDual.toDual ht₁))
  have hω : omegaDual ω = fun _ _ h ↦ pequivDual (ω h.ofDual) :=
    funext fun _ ↦ funext fun _ ↦ funext fun h ↦ omegaDual_apply ω h
  rw [hω, chainEvalBetween_dual ω s hs₁ hs₂, chainEvalBetween_dual ω t ht₁ ht₂] at heq_dual
  exact pequivDual_injective heq_dual

/-- Chain independence under `(PS6⁻∨)` in an `IsLffc` lattice. -/
theorem IsLffc.chainEvalBetween_eq_of_ps6MinusJoin {S : Type*} [Lattice S] {L : S → Type*}
    (h1 : IsLffc S) (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y))
    (h6 : SatisfiesPS6MinusJoin ω) {a b : S} (s t : SatChain S)
    (hs₁ : s.head = a) (hs₂ : s.last = b) (ht₁ : t.head = a) (ht₂ : t.last = b) :
    chainEvalBetween ω s hs₁ hs₂ = chainEvalBetween ω t ht₁ ht₂ :=
  _root_.Papers.arxiv_2504_05507.chainEvalBetween_eq_of_ps6MinusJoin
    ω h6 (h1.icc_finite a b) s t hs₁ hs₂ ht₁ ht₂

/-- Combined chain independence under `(PS6⁻)` on any finite interval `Set.Icc a b`. -/
theorem chainEvalBetween_eq_of_ps6Minus {S : Type*} [Lattice S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (h6 : SatisfiesPS6Minus ω)
    {a b : S} (hfin : (Set.Icc a b).Finite) (s t : SatChain S)
    (hs₁ : s.head = a) (hs₂ : s.last = b) (ht₁ : t.head = a) (ht₂ : t.last = b) :
    chainEvalBetween ω s hs₁ hs₂ = chainEvalBetween ω t ht₁ ht₂ := by
  rcases (satisfiesPS6Minus_iff ω).mp h6 with h6m | h6j
  · exact chainEvalBetween_eq_of_ps6MinusMeet ω h6m hfin s t hs₁ hs₂ ht₁ ht₂
  · exact chainEvalBetween_eq_of_ps6MinusJoin ω h6j hfin s t hs₁ hs₂ ht₁ ht₂

/-- Combined chain independence under `(PS6⁻)` in an `IsLffc` lattice. -/
theorem IsLffc.chainEvalBetween_eq_of_ps6Minus {S : Type*} [Lattice S] {L : S → Type*}
    (h1 : IsLffc S) (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y))
    (h6 : SatisfiesPS6Minus ω) {a b : S} (s t : SatChain S)
    (hs₁ : s.head = a) (hs₂ : s.last = b) (ht₁ : t.head = a) (ht₂ : t.last = b) :
    chainEvalBetween ω s hs₁ hs₂ = chainEvalBetween ω t ht₁ ht₂ :=
  _root_.Papers.arxiv_2504_05507.chainEvalBetween_eq_of_ps6Minus
    ω h6 (h1.icc_finite a b) s t hs₁ hs₂ ht₁ ht₂

/-! ### Extended Connections `phiFromOmega` (`def:phi-from-omega`, `lem:phi-from-omega`,
`lem:phi-concat`) -/

/-- Extended connection partial bijection `φ_{x, y}` (`def:phi-from-omega`) defined by evaluating
`ω` along any saturated chain from `x` to `y` in an `IsLffc` lattice satisfying `(PS6⁻)`. -/
noncomputable def phiFromOmega {S : Type*} [Lattice S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (h1 : IsLffc S)
    (_h6 : SatisfiesPS6Minus ω) {x y : S} (hxy : x ≤ y) : L x ≃. L y :=
  let hs := h1.exists_satChain_of_le hxy
  chainEvalBetween ω (Classical.choose hs) (Classical.choose_spec hs).1
    (Classical.choose_spec hs).2

/-- `phiFromOmega ω h1 h6 hxy` agrees with `chainEvalBetween ω s hs₁ hs₂` for any saturated
chain `s` from `x` to `y`. -/
theorem phiFromOmega_eq_chainEvalBetween {S : Type*} [Lattice S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (h1 : IsLffc S)
    (h6 : SatisfiesPS6Minus ω) {x y : S} (hxy : x ≤ y)
    (s : SatChain S) (hs₁ : s.head = x) (hs₂ : s.last = y) :
    phiFromOmega ω h1 h6 hxy = chainEvalBetween ω s hs₁ hs₂ :=
  h1.chainEvalBetween_eq_of_ps6Minus ω h6 _ s
    (Classical.choose_spec (h1.exists_satChain_of_le hxy)).1
    (Classical.choose_spec (h1.exists_satChain_of_le hxy)).2 hs₁ hs₂

/-- Evaluating `phiFromOmega` on a covering step `h : x ⋖ y` recovers `ω h`. -/
@[simp] theorem phiFromOmega_of_covBy {S : Type*} [Lattice S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (h1 : IsLffc S)
    (h6 : SatisfiesPS6Minus ω) {x y : S} (h : x ⋖ y) :
    phiFromOmega ω h1 h6 h.le = ω h := by
  rw [phiFromOmega_eq_chainEvalBetween ω h1 h6 h.le (satChainOfCovBy h)
    (head_satChainOfCovBy h) (last_satChainOfCovBy h)]
  exact chainEvalBetween_satChainOfCovBy ω h

/-- Evaluating `phiFromOmega` on `x ≤ x` (`lem:phi-from-omega`) yields `PEquiv.refl (L x)`. -/
@[simp] theorem phiFromOmega_refl {S : Type*} [Lattice S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (h1 : IsLffc S)
    (h6 : SatisfiesPS6Minus ω) (x : S) :
    phiFromOmega ω h1 h6 (le_refl x) = PEquiv.refl (L x) := by
  rw [phiFromOmega_eq_chainEvalBetween ω h1 h6 (le_refl x)
    (RelSeries.singleton _ x) (RelSeries.head_singleton x) (RelSeries.last_singleton x)]
  exact chainEvalBetween_singleton_of_eq ω x _ _

/-- Under `(PS3⁻)` and `(PS6⁻)` in an `IsLffc` lattice (`lem:phi-from-omega`), every nonempty
`phiFromOmega ω h1 h6 hxy` is a partial lattice isomorphism. -/
theorem isPartialLatticeIso_phiFromOmega {S : Type*} [Lattice S] {L : S → Type*}
    [∀ x, Lattice (L x)] (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (h1 : IsLffc S)
    (h3 : SatisfiesPS3Minus ω) (h6 : SatisfiesPS6Minus ω) {x y : S} (hxy : x ≤ y)
    (hne : phiFromOmega ω h1 h6 hxy ≠ ⊥) :
    IsPartialLatticeIso (phiFromOmega ω h1 h6 hxy) := by
  obtain ⟨s, hs₁, hs₂⟩ := h1.exists_satChain_of_le hxy
  rw [phiFromOmega_eq_chainEvalBetween ω h1 h6 hxy s hs₁ hs₂] at hne ⊢
  exact isPartialLatticeIso_chainEvalBetween ω ((satisfiesPS3Minus_iff ω).mp h3) s hs₁ hs₂ hne

/-- Concatenation law (`lem:phi-concat`): for `x ≤ y ≤ z`, `phiFromOmega` composes along
`y`. -/
theorem phiFromOmega_trans {S : Type*} [Lattice S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (h1 : IsLffc S)
    (h6 : SatisfiesPS6Minus ω) {x y z : S} (hxy : x ≤ y) (hyz : y ≤ z) :
    phiFromOmega ω h1 h6 (hxy.trans hyz) =
      (phiFromOmega ω h1 h6 hxy).trans (phiFromOmega ω h1 h6 hyz) := by
  obtain ⟨s₁, hs₁_hd, hs₁_lt⟩ := h1.exists_satChain_of_le hxy
  obtain ⟨s₂, hs₂_hd, hs₂_lt⟩ := h1.exists_satChain_of_le hyz
  let s := s₁.smash s₂ (hs₁_lt.trans hs₂_hd.symm)
  have hs_hd : s.head = x := (RelSeries.head_smash _).trans hs₁_hd
  have hs_lt : s.last = z := (RelSeries.last_smash _).trans hs₂_lt
  rw [phiFromOmega_eq_chainEvalBetween ω h1 h6 (hxy.trans hyz) s hs_hd hs_lt,
    phiFromOmega_eq_chainEvalBetween ω h1 h6 hxy s₁ hs₁_hd hs₁_lt,
    phiFromOmega_eq_chainEvalBetween ω h1 h6 hyz s₂ hs₂_hd hs₂_lt]
  exact chainEvalBetween_smash_mid ω s₁ s₂ hs₁_lt hs₂_hd hs_hd hs_lt

/-- Order-dual transport of `phiFromOmega` for comparable elements `x ≤ y` in `S`. -/
theorem phiFromOmega_dual {S : Type*} [Lattice S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (h1 : IsLffc S)
    (h6 : SatisfiesPS6Minus ω) {x y : S} (hxy : x ≤ y) :
    phiFromOmega (omegaDual ω) h1.dual ((satisfiesPS6Minus_dual_iff ω).mpr h6)
      (OrderDual.toDual_le_toDual.mpr hxy) =
      pequivDual (phiFromOmega ω h1 h6 hxy) := by
  obtain ⟨s, hs₁, hs₂⟩ := h1.exists_satChain_of_le hxy
  have hω : omegaDual ω = fun _ _ h ↦ pequivDual (ω h.ofDual) :=
    funext fun _ ↦ funext fun _ ↦ funext fun h ↦ omegaDual_apply ω h
  rw [phiFromOmega_eq_chainEvalBetween ω h1 h6 hxy s hs₁ hs₂,
    phiFromOmega_eq_chainEvalBetween (omegaDual ω) h1.dual
      ((satisfiesPS6Minus_dual_iff ω).mpr h6) (OrderDual.toDual_le_toDual.mpr hxy)
      s.dual ((SatChain.head_dual s).trans (congrArg OrderDual.toDual hs₂))
      ((SatChain.last_dual s).trans (congrArg OrderDual.toDual hs₁)),
    hω]
  exact chainEvalBetween_dual ω s hs₁ hs₂

/-- Order-dual transport of `phiFromOmega` indexed directly on `Sᵒᵈ`. -/
theorem phiFromOmega_omegaDual {S : Type*} [Lattice S] {L : S → Type*}
    (ω : ∀ ⦃x y : S⦄, x ⋖ y → (L x ≃. L y)) (h1 : IsLffc S)
    (h6 : SatisfiesPS6Minus ω) {x y : Sᵒᵈ} (hxy : x ≤ y) :
    phiFromOmega (omegaDual ω) h1.dual ((satisfiesPS6Minus_dual_iff ω).mpr h6) hxy =
      pequivDual (phiFromOmega ω h1 h6 (OrderDual.ofDual_le_ofDual.mpr hxy)) :=
  phiFromOmega_dual ω h1 h6 (OrderDual.ofDual_le_ofDual.mpr hxy)

/-! ### Cover-Closure Lemmas (`lem:join-from-cover`, `lem:meet-from-cover`) -/

private theorem sup_mem_of_isLowerSet_of_inf_covBy_aux {L : Type*} [Lattice L] [Finite L]
    {D : Set L} (hD : IsLowerSet D)
    (hcov : ∀ ⦃a b : L⦄, a ∈ D → b ∈ D → a ⊓ b ⋖ a → a ⊓ b ⋖ b → a ⊔ b ∈ D) :
    ∀ (n : ℕ) {a b : L}, (Set.Icc (a ⊓ b) (a ⊔ b)).ncard ≤ n →
      a ∈ D → b ∈ D → a ⊔ b ∈ D := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hcard ha hb
    by_cases hab : a ≤ b
    · rwa [sup_of_le_right hab]
    · by_cases hba : b ≤ a
      · rwa [sup_of_le_left hba]
      · have hlt_a : a ⊓ b < a := lt_of_le_of_ne inf_le_left fun h ↦ hab (h ▸ inf_le_right)
        have hlt_b : a ⊓ b < b := lt_of_le_of_ne inf_le_right fun h ↦ hba (h ▸ inf_le_left)
        obtain ⟨x₁, hx₁, hx₁_le⟩ :=
          exists_covBy_le_of_lt (Set.toFinite (Set.Icc (a ⊓ b) a)) hlt_a
        obtain ⟨y₁, hy₁, hy₁_le⟩ :=
          exists_covBy_le_of_lt (Set.toFinite (Set.Icc (a ⊓ b) b)) hlt_b
        have hx₁_mem : x₁ ∈ D := hD hx₁_le ha
        have hy₁_mem : y₁ ∈ D := hD hy₁_le hb
        have hne : x₁ ≠ y₁ := by
          intro heq
          have hx₁_le_b : x₁ ≤ b := heq ▸ hy₁_le
          exact hx₁.lt.not_ge (le_inf hx₁_le hx₁_le_b)
        have hinf : x₁ ⊓ y₁ = a ⊓ b := covBy_inf_eq_left_of_ne hx₁ hy₁ hne
        have hxy₁_mem : x₁ ⊔ y₁ ∈ D := hcov hx₁_mem hy₁_mem (hinf.symm ▸ hx₁) (hinf.symm ▸ hy₁)
        have hfin_ab : (Set.Icc (a ⊓ b) (a ⊔ b)).Finite := Set.toFinite _
        have hsup_a_eq : a ⊔ (x₁ ⊔ y₁) = a ⊔ y₁ := by
          rw [← sup_assoc, sup_of_le_left hx₁_le]
        have hinf_a_lt : a ⊓ b < a ⊓ (x₁ ⊔ y₁) :=
          lt_of_lt_of_le hx₁.lt (le_inf hx₁_le le_sup_left)
        have hcard_a : (Set.Icc (a ⊓ (x₁ ⊔ y₁)) (a ⊔ (x₁ ⊔ y₁))).ncard < n :=
          lt_of_lt_of_le
            (icc_ncard_lt_of_lt_of_le hfin_ab hinf_a_lt inf_le_sup
              (hsup_a_eq ▸ sup_le le_sup_left (hy₁_le.trans le_sup_right)))
            hcard
        have ha_y₁ : a ⊔ y₁ ∈ D :=
          hsup_a_eq ▸ ih _ hcard_a le_rfl ha hxy₁_mem
        have hsup_b_eq : b ⊔ (x₁ ⊔ y₁) = b ⊔ x₁ := by
          rw [sup_comm x₁ y₁, ← sup_assoc, sup_of_le_left hy₁_le]
        have hinf_b_lt : a ⊓ b < b ⊓ (x₁ ⊔ y₁) :=
          lt_of_lt_of_le hy₁.lt (le_inf hy₁_le le_sup_right)
        have hcard_b : (Set.Icc (b ⊓ (x₁ ⊔ y₁)) (b ⊔ (x₁ ⊔ y₁))).ncard < n :=
          lt_of_lt_of_le
            (icc_ncard_lt_of_lt_of_le hfin_ab hinf_b_lt inf_le_sup
              (hsup_b_eq ▸ sup_le le_sup_right (hx₁_le.trans le_sup_left)))
            hcard
        have hb_x₁ : b ⊔ x₁ ∈ D :=
          hsup_b_eq ▸ ih _ hcard_b le_rfl hb hxy₁_mem
        have hsup_final : (a ⊔ y₁) ⊔ (b ⊔ x₁) = a ⊔ b := by
          apply le_antisymm
          · exact sup_le (sup_le le_sup_left (hy₁_le.trans le_sup_right))
              (sup_le le_sup_right (hx₁_le.trans le_sup_left))
          · exact sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right)
        have hinf_final : a ⊓ b < (a ⊔ y₁) ⊓ (b ⊔ x₁) :=
          lt_of_lt_of_le hx₁.lt
            (le_inf (hx₁_le.trans le_sup_left) (le_sup_right : x₁ ≤ b ⊔ x₁))
        have hcard_final :
            (Set.Icc ((a ⊔ y₁) ⊓ (b ⊔ x₁)) ((a ⊔ y₁) ⊔ (b ⊔ x₁))).ncard < n :=
          lt_of_lt_of_le
            (icc_ncard_lt_of_lt_of_le hfin_ab hinf_final inf_le_sup hsup_final.le)
            hcard
        exact hsup_final ▸ ih _ hcard_final le_rfl ha_y₁ hb_x₁

/-- Join-closure from cover diamonds (`lem:join-from-cover`): in a finite lattice, a down-set
closed under joins of pairs `a, b` with `a ⊓ b ⋖ a` and `a ⊓ b ⋖ b` is closed under all binary
joins. -/
theorem sup_mem_of_isLowerSet_of_inf_covBy {L : Type*} [Lattice L] [Finite L]
    {D : Set L} (hD : IsLowerSet D)
    (hcov : ∀ ⦃a b : L⦄, a ∈ D → b ∈ D → a ⊓ b ⋖ a → a ⊓ b ⋖ b → a ⊔ b ∈ D)
    {a b : L} (ha : a ∈ D) (hb : b ∈ D) : a ⊔ b ∈ D :=
  sup_mem_of_isLowerSet_of_inf_covBy_aux hD hcov (Set.Icc (a ⊓ b) (a ⊔ b)).ncard le_rfl ha hb

/-- Meet-closure from cover diamonds (`lem:meet-from-cover`): in a finite lattice, an up-set
closed under meets of pairs `a, b` with `a ⋖ a ⊔ b` and `b ⋖ a ⊔ b` is closed under all binary
meets, proved dually via `OrderDual` from `sup_mem_of_isLowerSet_of_inf_covBy`. -/
theorem inf_mem_of_isUpperSet_of_covBy_sup {L : Type*} [Lattice L] [Finite L]
    {U : Set L} (hU : IsUpperSet U)
    (hcov : ∀ ⦃a b : L⦄, a ∈ U → b ∈ U → a ⋖ a ⊔ b → b ⋖ a ⊔ b → a ⊓ b ∈ U)
    {a b : L} (ha : a ∈ U) (hb : b ∈ U) : a ⊓ b ∈ U := by
  let D : Set Lᵒᵈ := OrderDual.ofDual ⁻¹' U
  have hD : IsLowerSet D := fun _ _ hle hx ↦ hU (OrderDual.ofDual_le_ofDual.mp hle) hx
  have hcov' : ∀ ⦃x y : Lᵒᵈ⦄, x ∈ D → y ∈ D → x ⊓ y ⋖ x → x ⊓ y ⋖ y → x ⊔ y ∈ D :=
    fun _ _ hx hy hxy₁ hxy₂ ↦ hcov hx hy hxy₁.ofDual hxy₂.ofDual
  exact sup_mem_of_isLowerSet_of_inf_covBy hD hcov'
    (a := OrderDual.toDual a) (b := OrderDual.toDual b) ha hb

end Papers.arxiv_2504_05507
