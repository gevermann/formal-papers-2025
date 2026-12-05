module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Katz, Xiaopan Lian, Alexandru
   Malekshahian, Andrey Shapiro, "A linear upper bound for zero-sum Ramsey numbers of bounded
   degree graphs", arXiv:2512.17790 (v2), https://arxiv.org/abs/2512.17790. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Kneser
public import PaperLib.GroupTheory.FiniteAbelian.SubgroupExponents
public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Tactic.Positivity

/-!
# Algebra Basics (Section 3 & Appendix A)

Algebraic preliminaries from Section 3 (`\label{sec.algebra}`) and Appendix A (`\label{sec.pfalg}`)
of Katz–Lian–Malekshahian–Shapiro (`arXiv:2512.17790`), plus `\psi(H, H')` subgroup lifting and
coset-avoidance helpers, proved under standard Lean axioms.

## Source correspondence
- `\label{thm:bascigroupthm}`: `fundamental_theorem_primary_decomposition`,
  `primaryComponent_antitone_zmod_pow`, `invariant_factor_decomposition`.
- `\label{Kneser}`: `kneser_coset_or_card_le`, `kneser_coset_or_card_le_set`,
  `exists_nontrivial_coset_of_one_lt_card_addStabilizer`, `addStabilizer_eq_bot_of_no_coset`,
  `card_add_sub_one_le_of_no_coset`, `card_add_singleton`, `kneser_step_add_singleton_le`,
  `card_le_natCard_sub_natCard_quotient_of_no_coset`, `card_lt_natCard_of_no_coset`.
- `\label{sumset}`: `sumset_coset_eq_univ_set`, `sumset_coset_eq_univ`,
  `mem_add_of_coset_of_card_quotient_image`.
- `\label{algebra2}`, `\label{fact:alg1}`, `\label{fact:alg2}`: `card_closure_mul_torsion_le`,
  `card_closure_le_mul_pow_div_torsion`, `natCard_sup_eq_mul_natCard_map`,
  `natCard_sup_closure_mul_card_ker_nsmul_le`,
  `subgroup_zmod_prime_pow_le`, `rank_eq_length_invariantFactors_of_addEquiv`.
- `\psi(H, H')`: `liftSubgroup`, `liftSubgroup_def`, `mem_liftSubgroup`, `le_liftSubgroup`,
  `natCard_liftSubgroup_eq`, `quotient_liftSubgroup_equiv`, `natCard_quotient_liftSubgroup_eq`,
  `liftSubgroup_lt_top_of_ne_top`, `coset_add_liftSubgroup_subset`.
-/

public section

namespace Papers.arxiv_2512_17790

open scoped Pointwise

/-! ### 1. Fundamental theorem, subgroup exponents, and invariant-factor rank -/

section FundamentalTheorem

private lemma zmod_ringEquivCongr_symm_cancel {α : Type*} (w : α → ℕ) (f : ∀ a, ZMod (w a))
    {a b : α} (h : a = b) {m : ℕ} (hm : w a = m) (hm' : m = w b) :
    ZMod.ringEquivCongr hm' (ZMod.ringEquivCongr hm (f a)) = f b := by subst h; subst hm; simp

private def piZModRevCongr {n : ℕ} {d a : Fin n → ℕ} (ha : ∀ i : Fin n, d i = a i.rev) :
    (∀ i : Fin n, ZMod (d i)) ≃+ ∀ j : Fin n, ZMod (a j) where
  toFun f j := ZMod.ringEquivCongr (by simpa using ha j.rev) (f j.rev)
  invFun g i := ZMod.ringEquivCongr (by simpa using (ha i).symm) (g i.rev)
  left_inv f := funext fun i ↦ zmod_ringEquivCongr_symm_cancel d f (Fin.rev_rev i) _ _
  right_inv g := funext fun j ↦ zmod_ringEquivCongr_symm_cancel a g (Fin.rev_rev j) _ _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

/-- Prime-power decomposition of the $p$-primary component with antitone positive exponents
summing to $v_p(|\Gamma|)$ (`\label{thm:bascigroupthm}` part 2). -/
theorem primaryComponent_antitone_zmod_pow {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    {p : ℕ} (hp : p.Prime) :
    ∃ (ℓ : ℕ) (β : Fin ℓ → ℕ),
      Antitone β ∧ (∀ j, 1 ≤ β j) ∧ (∑ j, β j = (Nat.card Γ).factorization p) ∧
      Nonempty (AddCommGroup.primaryComponent Γ p ≃+ ∀ j : Fin ℓ, ZMod (p ^ β j)) := by
  let K := AddCommGroup.primaryComponent Γ p
  let d := AddCommGroup.invariantFactors K
  have hd := AddCommGroup.isInvariantFactorChain_invariantFactors K
  obtain ⟨e⟩ := AddCommGroup.nonempty_addEquiv_invariantFactors K
  have hprod : d.prod = p ^ (Nat.card Γ).factorization p := by
    rw [AddCommGroup.prod_invariantFactors K, TauCeti.AddCommGroup.natCard_primaryComponent Γ hp]
  let a : Fin d.length → ℕ := fun i ↦ d[i].factorization p
  have ha_eq : ∀ i : Fin d.length, d[i.1] = p ^ a i := fun i ↦ by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (hprod ▸ List.dvd_prod (List.getElem_mem i.2))
    have hfk : a i = k := by
      dsimp only [a]; rw [Fin.getElem_fin, hk, hp.factorization_pow, Finsupp.single_eq_same]
    rw [hk, hfk]
  have ha_pos : ∀ i : Fin d.length, 1 ≤ a i := fun i ↦ by
    by_contra hlt
    exact (hd.one_lt (List.getElem_mem i.2)).ne' (by rw [ha_eq i, show a i = 0 by omega, pow_zero])
  have ha_mono : Monotone a := fun i j hij ↦ (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (by rw [← ha_eq i, ← ha_eq j]; exact hd.dvd_of_le hij)
  let β : Fin d.length → ℕ := fun j ↦ a j.rev
  have hβ_sum : ∑ j : Fin d.length, β j = (Nat.card Γ).factorization p := by
    apply Nat.pow_right_injective hp.two_le
    calc p ^ (∑ j : Fin d.length, β j)
        = ∏ j : Fin d.length, p ^ a j.rev := by rw [← Finset.prod_pow_eq_pow_sum]
      _ = ∏ i : Fin d.length, p ^ a i := Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl
      _ = ∏ i : Fin d.length, d[i.1] := Finset.prod_congr rfl fun i _ ↦ (ha_eq i).symm
      _ = p ^ (Nat.card Γ).factorization p := by rw [Fin.prod_univ_getElem d, hprod]
  exact ⟨d.length, β, fun _ _ h ↦ ha_mono (Fin.rev_le_rev.mpr h), fun j ↦ ha_pos j.rev,
    hβ_sum, ⟨e.trans (piZModRevCongr fun i ↦ by
      dsimp only [β]; rw [Fin.rev_rev, Fin.getElem_fin]; exact ha_eq i)⟩⟩

/-- **Fundamental theorem of finite abelian groups (primary Sylow decomposition,
`\label{thm:bascigroupthm}`)**: $\Gamma$ decomposes over $p \mid |\Gamma|$ into primary components
of order $p^{v_p(|\Gamma|)}$ with antitone prime-power factors. -/
theorem fundamental_theorem_primary_decomposition (Γ : Type*) [AddCommGroup Γ] [Finite Γ] :
    Nonempty (Γ ≃+ ∀ p : (Nat.card Γ).primeFactors, AddCommGroup.primaryComponent Γ p.1) ∧
      ∀ p : (Nat.card Γ).primeFactors,
        Nat.card (AddCommGroup.primaryComponent Γ p.1) = p.1 ^ (Nat.card Γ).factorization p.1 ∧
        ∃ (ℓ : ℕ) (β : Fin ℓ → ℕ),
          Antitone β ∧ (∀ j, 1 ≤ β j) ∧ (∑ j, β j = (Nat.card Γ).factorization p.1) ∧
          Nonempty (AddCommGroup.primaryComponent Γ p.1 ≃+ ∀ j : Fin ℓ, ZMod (p.1 ^ β j)) :=
  ⟨⟨(TauCeti.AddCommGroup.primaryDecomposition Γ).symm⟩, fun p ↦
    ⟨TauCeti.AddCommGroup.natCard_primaryComponent Γ (Nat.prime_of_mem_primeFactors p.2),
      primaryComponent_antitone_zmod_pow (Nat.prime_of_mem_primeFactors p.2)⟩⟩

/-- **Fundamental theorem of finite abelian groups (invariant factor form,
`\label{thm:bascigroupthm}`)**: $\Gamma$ has a unique invariant-factor decomposition. -/
theorem invariant_factor_decomposition (Γ : Type*) [AddCommGroup Γ] [Finite Γ] :
    ∃! d : List ℕ,
      AddCommGroup.IsInvariantFactorChain d ∧ Nonempty (Γ ≃+ ∀ i : Fin d.length, ZMod d[i]) :=
  AddCommGroup.existsUnique_invariantFactors Γ

/-- Subgroup exponent majorization in prime-power cyclic products (`\label{fact:alg1}`). -/
theorem subgroup_zmod_prime_pow_le {ι : Type*} [Finite ι] {p : ℕ} (hp : p.Prime)
    (a : ι → ℕ) (H : AddSubgroup (∀ i : ι, ZMod (p ^ a i))) :
    ∃ b : ι → ℕ, (∀ i, b i ≤ a i) ∧ Nonempty (H ≃+ ∀ i : ι, ZMod (p ^ b i)) :=
  AddCommGroup.exists_addEquiv_pi_zmod_pow_le_of_le hp a H

/-- Minimal generator rank equals the number of invariant factors (`\label{fact:alg2}`). -/
theorem rank_eq_length_invariantFactors_of_addEquiv {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    {d : List ℕ} (hd : AddCommGroup.IsInvariantFactorChain d)
    (e : Γ ≃+ ∀ i : Fin d.length, ZMod d[i]) : AddGroup.rank Γ = d.length := by
  rw [AddCommGroup.rank_eq_length_invariantFactors Γ,
    AddCommGroup.invariantFactors_eq_iff.mpr ⟨hd, ⟨e⟩⟩]

end FundamentalTheorem

/-! ### 2. Kneser's theorem and coset-avoidance bounds (`\label{Kneser}`) -/

section KneserSection

/-- If a nonempty finset `s` avoids all nontrivial-subgroup cosets, its stabilizer is trivial. -/
theorem addStabilizer_eq_bot_of_no_coset {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {s : Finset Γ} (hs : s.Nonempty)
    (hno : ¬ ∃ (H : AddSubgroup Γ) (r : Γ), H ≠ ⊥ ∧ ∀ h ∈ H, r + h ∈ s) :
    AddAction.stabilizer Γ s = ⊥ ∧ s.addStabilizer.card = 1 := by
  have hbot : AddAction.stabilizer Γ s = ⊥ := by
    by_contra hne; obtain ⟨r, hr⟩ := hs
    refine hno ⟨AddAction.stabilizer Γ s, r, hne, fun h hh ↦ ?_⟩
    have hmem : h +ᵥ r ∈ h +ᵥ s := Finset.vadd_mem_vadd_finset hr
    rwa [AddAction.mem_stabilizer_iff.mp hh, vadd_eq_add, add_comm] at hmem
  exact ⟨hbot, by rw [Finset.card_addStabilizer_eq_natCard hs, hbot]; exact Nat.card_unique⟩

/-- If `s` is nonempty and `1 < s.addStabilizer.card`, then `s` contains a nontrivial coset. -/
theorem exists_nontrivial_coset_of_one_lt_card_addStabilizer {Γ : Type*} [AddCommGroup Γ]
    [DecidableEq Γ] {s : Finset Γ} (hs : s.Nonempty) (hstab : 1 < s.addStabilizer.card) :
    ∃ (H : AddSubgroup Γ) (r : Γ), H ≠ ⊥ ∧ ∀ h ∈ H, r + h ∈ s := by
  by_contra hno; have h1 := (addStabilizer_eq_bot_of_no_coset hs hno).2; omega

/-- **Kneser's theorem (coset disjunction form, `\label{Kneser}`)**: for nonempty finite subsets
$A, B \subseteq \Gamma$, either $|A + B| \ge \min\{|\Gamma|, |A| + |B| - 1\}$ or $A + B$ contains
a coset $r + H$ of a nontrivial subgroup $H \neq \bot$. -/
theorem kneser_coset_or_card_le {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {A B : Finset Γ} (hA : A.Nonempty) (hB : B.Nonempty) :
    min (Nat.card Γ) (A.card + B.card - 1) ≤ (A + B).card ∨
      ∃ (H : AddSubgroup Γ) (r : Γ), H ≠ ⊥ ∧ ∀ h ∈ H, r + h ∈ A + B := by
  by_cases hcos : ∃ (H : AddSubgroup Γ) (r : Γ), H ≠ ⊥ ∧ ∀ h ∈ H, r + h ∈ A + B
  · exact Or.inr hcos
  · left; have hkn := Finset.card_add_card_le_card_add_add_natCard_stabilizer hA hB
    rw [(addStabilizer_eq_bot_of_no_coset (hA.add hB) hcos).1, Nat.card_unique] at hkn
    exact (min_le_right _ _).trans (by omega)

/-- **Kneser's theorem (set-coset disjunction form, `\label{Kneser}`)**: either
$|A + B| \ge \min\{|\Gamma|, |A| + |B| - 1\}$ or $A + B$ contains a coset $r +ᵥ H$. -/
theorem kneser_coset_or_card_le_set {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {A B : Finset Γ} (hA : A.Nonempty) (hB : B.Nonempty) :
    min (Nat.card Γ) (A.card + B.card - 1) ≤ (A + B).card ∨
      ∃ (H : AddSubgroup Γ) (r : Γ), H ≠ ⊥ ∧ r +ᵥ (H : Set Γ) ⊆ ((A + B : Finset Γ) : Set Γ) :=
  (kneser_coset_or_card_le hA hB).elim Or.inl fun ⟨H, r, hH, hr⟩ ↦ Or.inr ⟨H, r, hH,
    fun _ hx ↦ let ⟨h, hh, hrx⟩ := Set.mem_vadd_set.mp hx; hrx ▸ Finset.mem_coe.mpr (hr h hh)⟩

/-- When `A + B` avoids all nontrivial-subgroup cosets, `A.card + B.card - 1 ≤ (A + B).card`. -/
theorem card_add_sub_one_le_of_no_coset {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {A B : Finset Γ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hno : ¬ ∃ (H : AddSubgroup Γ) (r : Γ), H ≠ ⊥ ∧ ∀ h ∈ H, r + h ∈ A + B) :
    A.card + B.card - 1 ≤ (A + B).card := by
  have hkn := Finset.card_add_card_le_card_add_add_natCard_stabilizer hA hB
  rw [(addStabilizer_eq_bot_of_no_coset (hA.add hB) hno).1, Nat.card_unique] at hkn; omega

/-- Translating a finset by a constant preserves cardinality: `(S + {c}).card = S.card`. -/
theorem card_add_singleton {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    (S : Finset Γ) (c : Γ) : (S + {c}).card = S.card := by
  rw [Finset.add_singleton]; exact Finset.card_vadd_finset _ S

/-- Translating a finset by a constant preserves coset containment. -/
theorem exists_coset_add_singleton_iff {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    (S : Finset Γ) (c : Γ) (H : AddSubgroup Γ) :
    (∃ r : Γ, ∀ h ∈ H, r + h ∈ S + {c}) ↔ (∃ r : Γ, ∀ h ∈ H, r + h ∈ S) := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r - c, fun h hh ↦ ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r + c, fun h hh ↦
    Finset.mem_add.mpr ⟨r + h, hr h hh, c, Finset.mem_singleton_self c, by abel⟩⟩⟩
  obtain ⟨s, hs, y, hy, hsy⟩ := Finset.mem_add.mp (hr h hh); rw [Finset.mem_singleton] at hy
  rwa [show r - c + h = s by rw [sub_add_eq_add_sub, ← hsy, hy, add_sub_cancel_right]]

/-- Kneser growth step with a constant shift `c` (`Remark \ref{oplus}`): when `S + B + {c}`
avoids all nontrivial-subgroup cosets, `S.card + B.card - 1 ≤ (S + B + {c}).card`. -/
theorem kneser_step_add_singleton_le {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {S B : Finset Γ} (hS : S.Nonempty) (hB : B.Nonempty) (c : Γ)
    (hno : ¬ ∃ (H : AddSubgroup Γ) (r : Γ), H ≠ ⊥ ∧ ∀ h ∈ H, r + h ∈ S + B + {c}) :
    S.card + B.card - 1 ≤ (S + B + {c}).card := by
  have hno' : ¬ ∃ (H : AddSubgroup Γ) (r : Γ), H ≠ ⊥ ∧ ∀ h ∈ H, r + h ∈ S + B := by
    rintro ⟨H, r, hH, hr⟩
    obtain ⟨r', hr'⟩ := (exists_coset_add_singleton_iff (S + B) c H).mpr ⟨r, hr⟩
    exact hno ⟨H, r', hH, hr'⟩
  rw [card_add_singleton]; exact card_add_sub_one_le_of_no_coset hS hB hno'

/-- Coset-avoidance cardinality bound (used in `Theorem \ref{K_size}`): if `S : Finset Γ` avoids
all cosets of `H`, then `S.card ≤ Nat.card (Γ ⧸ H) * (Nat.card H - 1)` and
`S.card + Nat.card (Γ ⧸ H) ≤ Nat.card Γ`. -/
theorem card_le_natCard_sub_natCard_quotient_of_no_coset {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    (H : AddSubgroup Γ) (S : Finset Γ) (hno : ¬ ∃ r : Γ, ∀ h ∈ H, r + h ∈ S) :
    S.card ≤ Nat.card (Γ ⧸ H) * (Nat.card H - 1) ∧ S.card + Nat.card (Γ ⧸ H) ≤ Nat.card Γ := by
  classical
  let _ := Fintype.ofFinite Γ; let _ := Fintype.ofFinite (Γ ⧸ H); let _ := Fintype.ofFinite H
  let π := QuotientAddGroup.mk' H
  have hfiber : ∀ q : Γ ⧸ H, (S.filter fun x ↦ π x = q).card ≤ Nat.card H - 1 := by
    intro q; obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective H q
    let F : Finset Γ := Finset.univ.filter fun x ↦ π x = π r
    let eF : F ≃ H :=
      { toFun := fun x ↦ ⟨x.1 - r, (QuotientAddGroup.eq_zero_iff (x.1 - r)).mp (by
          change π (x.1 - r) = 0; rw [map_sub, (Finset.mem_filter.mp x.2).2, sub_self])⟩
        invFun := fun h ↦ ⟨r + h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h0 : π h.1 = 0 := (QuotientAddGroup.eq_zero_iff h.1).mpr h.2
          change π (r + h.1) = π r; rw [map_add, h0, add_zero]⟩⟩
        left_inv := fun x ↦ Subtype.ext (add_sub_cancel r x.1)
        right_inv := fun h ↦ Subtype.ext (add_sub_cancel_left r h.1) }
    have hF_card : F.card = Nat.card H := by
      rw [← Fintype.card_coe, Fintype.card_congr eF]
      convert (Nat.card_eq_fintype_card (α := H)).symm
    have hsub : S.filter (fun x ↦ π x = π r) ⊂ F :=
      Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, fun heq ↦ by
        refine hno ⟨r, fun h hh ↦ ?_⟩
        have h0 : π h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hh
        have hxF : r + h ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, h0, add_zero]⟩
        exact (Finset.mem_filter.mp (heq ▸ hxF)).1⟩
    exact Nat.le_sub_one_of_lt (hF_card ▸ Finset.card_lt_card hsub)
  have hbound₁ : S.card ≤ Nat.card (Γ ⧸ H) * (Nat.card H - 1) := calc
    S.card = ∑ q : Γ ⧸ H, (S.filter fun x ↦ π x = q).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
    _ ≤ ∑ _q : Γ ⧸ H, (Nat.card H - 1) := Finset.sum_le_sum fun q _ ↦ hfiber q
    _ = Nat.card (Γ ⧸ H) * (Nat.card H - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hmul_sub : Nat.card (Γ ⧸ H) * (Nat.card H - 1) + Nat.card (Γ ⧸ H) = Nat.card Γ := calc
    Nat.card (Γ ⧸ H) * (Nat.card H - 1) + Nat.card (Γ ⧸ H)
        = Nat.card (Γ ⧸ H) * ((Nat.card H - 1) + 1) := by ring
    _ = Nat.card H * H.index := by rw [Nat.sub_add_cancel Nat.card_pos, mul_comm,
        AddSubgroup.index_eq_card]
    _ = Nat.card Γ := AddSubgroup.card_mul_index H
  exact ⟨hbound₁, by omega⟩

/-- If `Γ` is nontrivial and `S` avoids all nontrivial-subgroup cosets, `S.card < Nat.card Γ`. -/
theorem card_lt_natCard_of_no_coset {Γ : Type*} [AddCommGroup Γ] [Finite Γ] [Nontrivial Γ]
    (S : Finset Γ) (hno : ¬ ∃ (H : AddSubgroup Γ) (r : Γ), H ≠ ⊥ ∧ ∀ h ∈ H, r + h ∈ S) :
    S.card < Nat.card Γ := by
  have hbound := (card_le_natCard_sub_natCard_quotient_of_no_coset ⊤ S
    fun ⟨r, hr⟩ ↦ hno ⟨⊤, r, top_ne_bot, hr⟩).2
  have hq : Nat.card (Γ ⧸ (⊤ : AddSubgroup Γ)) = 1 := by
    have : Subsingleton (Γ ⧸ (⊤ : AddSubgroup Γ)) := ⟨fun x y ↦ by
      induction x using QuotientAddGroup.induction_on with | H a =>
      induction y using QuotientAddGroup.induction_on with | H b =>
      exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_top _)⟩
    exact Nat.card_unique
  omega

end KneserSection

/-! ### 3. Sumset lemma (`\label{sumset}`) -/

section SumsetSection

/-- **Lemma `sumset` (`\label{sumset}`, set form)**: if `A` contains `r + H` and `B` surjects onto
`Γ ⧸ H`, then `A + B = Set.univ`. -/
theorem sumset_coset_eq_univ_set {Γ : Type*} [AddCommGroup Γ] {H : AddSubgroup Γ} {r : Γ}
    {A B : Set Γ} (hA : ∀ h ∈ H, r + h ∈ A)
    (hB : QuotientAddGroup.mk' H '' B = Set.univ) : A + B = Set.univ := by
  ext g; refine ⟨fun _ ↦ Set.mem_univ g, fun _ ↦ ?_⟩
  obtain ⟨b, hbB, hbeq⟩ : QuotientAddGroup.mk' H (g - r) ∈ QuotientAddGroup.mk' H '' B :=
    hB ▸ Set.mem_univ _
  have hdiff : b - (g - r) ∈ H := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change QuotientAddGroup.mk' H (b - (g - r)) = 0; rw [map_sub, hbeq, sub_self]
  exact ⟨r + -(b - (g - r)), hA _ (H.neg_mem hdiff), b, hbB, by abel_nf⟩

/-- **Lemma `sumset` (`\label{sumset}`, finset form)**: if `A` contains `r + H` and `mk' H '' B`
has cardinality `Nat.card (Γ ⧸ H)`, then `((A + B : Finset Γ) : Set Γ) = Set.univ`. -/
theorem sumset_coset_eq_univ {Γ : Type*} [AddCommGroup Γ] [Finite Γ] [DecidableEq Γ]
    {H : AddSubgroup Γ} {r : Γ} {A B : Finset Γ} (hA : ∀ h ∈ H, r + h ∈ A)
    (hB : Nat.card ↥(QuotientAddGroup.mk' H '' (B : Set Γ)) = Nat.card (Γ ⧸ H)) :
    ((A + B : Finset Γ) : Set Γ) = Set.univ := by
  classical
  let _ := Fintype.ofFinite (Γ ⧸ H)
  have hcard : (B.image (QuotientAddGroup.mk' H)).card = Fintype.card (Γ ⧸ H) := by
    rw [← Nat.card_eq_fintype_card, ← hB, ← Finset.coe_image, Nat.card_coe_set_eq,
      Set.ncard_coe_finset]
  have hB_set : QuotientAddGroup.mk' H '' (B : Set Γ) = Set.univ := by
    rw [← Finset.coe_image, Finset.eq_univ_of_card _ hcard, Finset.coe_univ]
  rw [Finset.coe_add]
  exact sumset_coset_eq_univ_set (fun h hh ↦ Finset.mem_coe.mpr (hA h hh)) hB_set

/-- Elementwise corollary of `sumset_coset_eq_univ` with finset image cardinality. -/
theorem mem_add_of_coset_of_card_quotient_image {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    [DecidableEq Γ] {H : AddSubgroup Γ} [DecidableEq (Γ ⧸ H)] {r : Γ} {A B : Finset Γ}
    (hA : ∀ h ∈ H, r + h ∈ A)
    (hB : (B.image (QuotientAddGroup.mk' H)).card = Nat.card (Γ ⧸ H)) (g : Γ) : g ∈ A + B := by
  have hB' : Nat.card ↥(QuotientAddGroup.mk' H '' (B : Set Γ)) = Nat.card (Γ ⧸ H) := by
    rw [← Finset.coe_image, Nat.card_coe_set_eq, Set.ncard_coe_finset]; exact hB
  rw [← Finset.mem_coe, sumset_coset_eq_univ hA hB']; exact Set.mem_univ g

end SumsetSection

/-! ### 4. Quotient subgroup lifting (`\psi(H, H')`) and Lemma `algebra2` (`\label{algebra2}`) -/

section Algebra2AndLift

/-- Lifted subgroup $\psi(H, H') \le \Gamma$ (`zero_sum.tex:869`). -/
def liftSubgroup {Γ : Type*} [AddCommGroup Γ]
    (H' : AddSubgroup Γ) (H : AddSubgroup (Γ ⧸ H')) : AddSubgroup Γ :=
  H.comap (QuotientAddGroup.mk' H')

/-- Definitional unfolding of `liftSubgroup`. -/
theorem liftSubgroup_def {Γ : Type*} [AddCommGroup Γ]
    (H' : AddSubgroup Γ) (H : AddSubgroup (Γ ⧸ H')) :
    liftSubgroup H' H = H.comap (QuotientAddGroup.mk' H') := by rfl

/-- Membership characterization for `liftSubgroup`. -/
@[simp] theorem mem_liftSubgroup {Γ : Type*} [AddCommGroup Γ]
    (H' : AddSubgroup Γ) (H : AddSubgroup (Γ ⧸ H')) {g : Γ} :
    g ∈ liftSubgroup H' H ↔ QuotientAddGroup.mk' H' g ∈ H := by rfl

/-- Coset-representative description of `liftSubgroup` (`zero_sum.tex:869`). -/
theorem mem_liftSubgroup_iff_exists_add {Γ : Type*} [AddCommGroup Γ]
    (H' : AddSubgroup Γ) (H : AddSubgroup (Γ ⧸ H')) {g : Γ} :
    g ∈ liftSubgroup H' H ↔ ∃ a : Γ, QuotientAddGroup.mk' H' a ∈ H ∧ ∃ h ∈ H', g = a + h := by
  refine ⟨fun hg ↦ ⟨g, (mem_liftSubgroup H' H).mp hg, 0, H'.zero_mem, (add_zero g).symm⟩, ?_⟩
  rintro ⟨a, ha, h, hh, rfl⟩
  have h0 : QuotientAddGroup.mk' H' h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hh
  rwa [mem_liftSubgroup, map_add, h0, add_zero]

/-- `H'` is contained in `liftSubgroup H' H`. -/
theorem le_liftSubgroup {Γ : Type*} [AddCommGroup Γ]
    (H' : AddSubgroup Γ) (H : AddSubgroup (Γ ⧸ H')) : H' ≤ liftSubgroup H' H := fun g hg ↦ by
  have h0 : QuotientAddGroup.mk' H' g = 0 := (QuotientAddGroup.eq_zero_iff g).mpr hg
  rw [mem_liftSubgroup, h0]; exact H.zero_mem

@[simp] theorem liftSubgroup_bot {Γ : Type*} [AddCommGroup Γ] (H' : AddSubgroup Γ) :
    liftSubgroup H' ⊥ = H' := by ext g; simp [QuotientAddGroup.eq_zero_iff]

@[simp] theorem liftSubgroup_top {Γ : Type*} [AddCommGroup Γ] (H' : AddSubgroup Γ) :
    liftSubgroup H' ⊤ = ⊤ := by ext g; simp

@[simp] theorem liftSubgroup_eq_top_iff {Γ : Type*} [AddCommGroup Γ]
    (H' : AddSubgroup Γ) (H : AddSubgroup (Γ ⧸ H')) : liftSubgroup H' H = ⊤ ↔ H = ⊤ := by
  refine ⟨fun htop ↦ eq_top_iff.mpr fun q _ ↦ ?_, fun h ↦ h ▸ liftSubgroup_top H'⟩
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H' q
  rw [← mem_liftSubgroup, htop]; exact AddSubgroup.mem_top g

@[simp] theorem liftSubgroup_eq_left_iff {Γ : Type*} [AddCommGroup Γ]
    (H' : AddSubgroup Γ) (H : AddSubgroup (Γ ⧸ H')) : liftSubgroup H' H = H' ↔ H = ⊥ := by
  refine ⟨fun heq ↦ eq_bot_iff.mpr fun q hq ↦ ?_, fun h ↦ h ▸ liftSubgroup_bot H'⟩
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H' q
  exact (QuotientAddGroup.eq_zero_iff g).mpr (heq ▸ (mem_liftSubgroup H' H).mpr hq)

/-- If `H ≠ ⊤`, then `liftSubgroup H' H < ⊤`. -/
theorem liftSubgroup_lt_top_of_ne_top {Γ : Type*} [AddCommGroup Γ]
    (H' : AddSubgroup Γ) {H : AddSubgroup (Γ ⧸ H')} (hH : H ≠ ⊤) : liftSubgroup H' H < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ hH ((liftSubgroup_eq_top_iff H' H).mp htop)

/-- If `H ≠ ⊥`, then `H' < liftSubgroup H' H`. -/
theorem lt_liftSubgroup_of_ne_bot {Γ : Type*} [AddCommGroup Γ]
    (H' : AddSubgroup Γ) {H : AddSubgroup (Γ ⧸ H')} (hH : H ≠ ⊥) : H' < liftSubgroup H' H :=
  lt_of_le_of_ne (le_liftSubgroup H' H) fun heq ↦ hH ((liftSubgroup_eq_left_iff H' H).mp heq.symm)

/-- Cardinality of `liftSubgroup H' H`: `|ψ(H, H')| = |H| * |H'|`. -/
theorem natCard_liftSubgroup_eq {Γ : Type*} [AddCommGroup Γ]
    (H' : AddSubgroup Γ) (H : AddSubgroup (Γ ⧸ H')) :
    Nat.card (liftSubgroup H' H) = Nat.card H * Nat.card H' := by
  let π := QuotientAddGroup.mk' H'
  let φ : liftSubgroup H' H →+ H :=
    { toFun := fun x ↦ ⟨π x.1, (mem_liftSubgroup H' H).mp x.2⟩
      map_zero' := Subtype.ext (map_zero π), map_add' := fun x y ↦ Subtype.ext (map_add π x.1 y.1) }
  have hφ_surj : Function.Surjective φ := fun ⟨q, hq⟩ ↦
    let ⟨g, hg⟩ := QuotientAddGroup.mk'_surjective H' q
    ⟨⟨g, (mem_liftSubgroup H' H).mpr (hg ▸ hq)⟩, Subtype.ext hg⟩
  have hker_eq : Nat.card φ.ker = Nat.card H' :=
    Nat.card_congr ⟨fun x ↦ ⟨x.1.1, (QuotientAddGroup.eq_zero_iff _).mp
      (congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.2))⟩,
      fun h ↦ ⟨⟨h.1, le_liftSubgroup H' H h.2⟩,
        by rw [AddMonoidHom.mem_ker]; exact Subtype.ext ((QuotientAddGroup.eq_zero_iff _).mpr h.2)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hquot : Nat.card (↥(liftSubgroup H' H) ⧸ φ.ker) = Nat.card H :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
  have hmul := AddSubgroup.card_mul_index φ.ker
  rw [AddSubgroup.index_eq_card, hker_eq, hquot, mul_comm] at hmul; exact hmul.symm

/-- Third isomorphism theorem for `liftSubgroup`: `(Γ ⧸ H') ⧸ H ≃+ Γ ⧸ liftSubgroup H' H`. -/
noncomputable def quotient_liftSubgroup_equiv {Γ : Type*} [AddCommGroup Γ]
    (H' : AddSubgroup Γ) (H : AddSubgroup (Γ ⧸ H')) :
    ((Γ ⧸ H') ⧸ H) ≃+ (Γ ⧸ liftSubgroup H' H) :=
  let φ : (Γ ⧸ H') →+ (Γ ⧸ liftSubgroup H' H) :=
    QuotientAddGroup.lift H' (QuotientAddGroup.mk' (liftSubgroup H' H)) (fun g hg ↦ by
      rw [AddMonoidHom.mem_ker]
      exact (QuotientAddGroup.eq_zero_iff g).mpr (le_liftSubgroup H' H hg))
  QuotientAddGroup.liftEquiv H (φ := φ)
    (fun z ↦ let ⟨g, hg⟩ := QuotientAddGroup.mk'_surjective (liftSubgroup H' H) z
      ⟨QuotientAddGroup.mk' H' g, hg⟩)
    (by
      ext q; obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H' q; rw [AddMonoidHom.mem_ker]
      have h0 : QuotientAddGroup.mk' (liftSubgroup H' H) g = 0 ↔ g ∈ liftSubgroup H' H :=
        QuotientAddGroup.eq_zero_iff g
      change QuotientAddGroup.mk' H' g ∈ H ↔ QuotientAddGroup.mk' (liftSubgroup H' H) g = 0
      rw [h0, mem_liftSubgroup])

/-- Quotient order identity: `Nat.card (Γ ⧸ liftSubgroup H' H) = Nat.card ((Γ ⧸ H') ⧸ H)`. -/
theorem natCard_quotient_liftSubgroup_eq {Γ : Type*} [AddCommGroup Γ]
    (H' : AddSubgroup Γ) (H : AddSubgroup (Γ ⧸ H')) :
    Nat.card (Γ ⧸ liftSubgroup H' H) = Nat.card ((Γ ⧸ H') ⧸ H) :=
  Nat.card_congr (quotient_liftSubgroup_equiv H' H).symm.toEquiv

/-- Multiplicative index identity across lifted quotients. -/
theorem natCard_quotient_liftSubgroup_mul {Γ : Type*} [AddCommGroup Γ]
    (H' : AddSubgroup Γ) (H : AddSubgroup (Γ ⧸ H')) :
    Nat.card (Γ ⧸ liftSubgroup H' H) * Nat.card H = Nat.card (Γ ⧸ H') := by
  rw [natCard_quotient_liftSubgroup_eq, mul_comm, ← AddSubgroup.index_eq_card]
  exact AddSubgroup.card_mul_index H

/-- Strict quotient reduction by at least a factor of `2` when `H ≠ ⊥`. -/
theorem two_mul_natCard_quotient_liftSubgroup_le {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    (H' : AddSubgroup Γ) {H : AddSubgroup (Γ ⧸ H')} (hH : H ≠ ⊥) :
    2 * Nat.card (Γ ⧸ liftSubgroup H' H) ≤ Nat.card (Γ ⧸ H') := by
  have hcardH : 2 ≤ Nat.card H := by
    by_contra hlt; have hpos : 0 < Nat.card H := Nat.card_pos
    exact hH (AddSubgroup.card_eq_one.mp (by omega))
  calc 2 * Nat.card (Γ ⧸ liftSubgroup H' H)
      ≤ Nat.card H * Nat.card (Γ ⧸ liftSubgroup H' H) := Nat.mul_le_mul_right _ hcardH
    _ = Nat.card (Γ ⧸ H') := by rw [mul_comm, natCard_quotient_liftSubgroup_mul]

/-- Strict quotient drop when `H ≠ ⊥`. -/
theorem natCard_quotient_liftSubgroup_lt {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    (H' : AddSubgroup Γ) {H : AddSubgroup (Γ ⧸ H')} (hH : H ≠ ⊥) :
    Nat.card (Γ ⧸ liftSubgroup H' H) < Nat.card (Γ ⧸ H') := by
  have hpos : 0 < Nat.card (Γ ⧸ liftSubgroup H' H) := Nat.card_pos
  have h2 := two_mul_natCard_quotient_liftSubgroup_le H' hH; omega

/-- Joining `H'` with `K` coincides with lifting `K.map (mk' H')` through `liftSubgroup`. -/
theorem sup_eq_liftSubgroup_map {Γ : Type*} [AddCommGroup Γ] (H' K : AddSubgroup Γ) :
    H' ⊔ K = liftSubgroup H' (K.map (QuotientAddGroup.mk' H')) := by
  ext g; rw [mem_liftSubgroup, AddSubgroup.mem_map, AddSubgroup.mem_sup]
  refine ⟨fun ⟨h, hh, k, hk, hhk⟩ ↦ ?_, fun ⟨k, hk, hkq⟩ ↦ ?_⟩
  · have h0 : QuotientAddGroup.mk' H' h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hh
    exact ⟨k, hk, by rw [← hhk, map_add, h0, zero_add]⟩
  · have hdiff : g - k ∈ H' := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change QuotientAddGroup.mk' H' (g - k) = 0; rw [map_sub, hkq, sub_self]
    exact ⟨g - k, hdiff, k, hk, sub_add_cancel g k⟩

/-- Inductive coset-lifting step for `embG` (`zero_sum.tex:964-968`). -/
theorem coset_add_liftSubgroup_subset {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {H' : AddSubgroup Γ} {H : AddSubgroup (Γ ⧸ H')} {r₀ r₁ : Γ} {A B : Finset Γ}
    (hA : ∀ h ∈ H', r₀ + h ∈ A)
    (hB : ∀ q ∈ H, ∃ b ∈ B, QuotientAddGroup.mk' H' b = QuotientAddGroup.mk' H' r₁ + q) :
    ∀ x ∈ liftSubgroup H' H, (r₀ + r₁) + x ∈ A + B := by
  intro x hx; obtain ⟨b, hbB, hbeq⟩ := hB _ ((mem_liftSubgroup H' H).mp hx)
  have hdiff : r₁ + x - b ∈ H' := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change QuotientAddGroup.mk' H' (r₁ + x - b) = 0; rw [map_sub, map_add, hbeq, sub_self]
  exact Finset.mem_add.mpr ⟨r₀ + (r₁ + x - b), hA _ hdiff, b, hbB, by abel⟩

/-- **Lemma `algebra2` (`\label{algebra2}`, $\mathbb{N}$ form)**:
$|\langle X \rangle| \cdot |\ker(\kappa \cdot -)| \le |\Gamma| \cdot \kappa^{|X|}$. -/
theorem card_closure_mul_torsion_le {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    {κ : ℕ} (hκ : 0 < κ) (X : Finset Γ) :
    Nat.card (AddSubgroup.closure (X : Set Γ)) *
        Nat.card (nsmulAddMonoidHom (α := Γ) κ).ker ≤ Nat.card Γ * κ ^ X.card :=
  AddCommGroup.natCard_closure_mul_card_ker_nsmul_le Γ hκ X

/-- **Lemma `algebra2` (`\label{algebra2}`, $\mathbb{R}$ form)**:
$|\langle X \rangle| \le |\Gamma| \cdot \kappa^{|X|} / |\ker(\kappa \cdot -)|$. -/
theorem card_closure_le_mul_pow_div_torsion {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    {κ : ℕ} (hκ : 0 < κ) (X : Finset Γ) :
    (Nat.card (AddSubgroup.closure (X : Set Γ)) : ℝ) ≤
      (Nat.card Γ : ℝ) * (κ : ℝ) ^ X.card /
        (Nat.card (nsmulAddMonoidHom (α := Γ) κ).ker : ℝ) :=
  AddCommGroup.natCard_closure_le_mul_pow_div_card_ker_nsmul Γ hκ X

/-- Number of elements $g \in \Gamma$ with $\kappa \cdot g = 0$ equals
`Nat.card (nsmulAddMonoidHom κ).ker`. -/
theorem natCard_ker_nsmul_eq_card_filter {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    [DecidableEq Γ] (κ : ℕ) :
    Nat.card (nsmulAddMonoidHom (α := Γ) κ).ker =
      (Finset.univ.filter fun g : Γ ↦ κ • g = 0).card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    ⟨fun x ↦ ⟨x.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using AddMonoidHom.mem_ker.mp x.2⟩⟩,
     fun x ↦ ⟨x.1, AddMonoidHom.mem_ker.mpr (by simpa using (Finset.mem_filter.mp x.2).2)⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The order of `H' ⊔ K` equals `Nat.card H' * Nat.card (K.map (QuotientAddGroup.mk' H'))`. -/
theorem natCard_sup_eq_mul_natCard_map {Γ : Type*} [AddCommGroup Γ] (H' K : AddSubgroup Γ) :
    Nat.card ↥(H' ⊔ K) = Nat.card H' * Nat.card ↥(K.map (QuotientAddGroup.mk' H')) := by
  rw [sup_eq_liftSubgroup_map, natCard_liftSubgroup_eq, mul_comm]

/-- Quotient closure–torsion bound for `H' ⊔ AddSubgroup.closure X` (used in `\label{phase_1}`). -/
theorem natCard_sup_closure_mul_card_ker_nsmul_le {Γ : Type*} [AddCommGroup Γ] [Finite Γ]
    (H' : AddSubgroup Γ) {κ : ℕ} (hκ : 0 < κ) (X : Finset Γ) :
    Nat.card ↥(H' ⊔ AddSubgroup.closure (X : Set Γ)) *
        Nat.card (nsmulAddMonoidHom (α := Γ ⧸ H') κ).ker ≤ Nat.card Γ * κ ^ X.card := by
  classical
  set Y : Finset (Γ ⧸ H') := X.image (QuotientAddGroup.mk' H')
  have hsup : Nat.card ↥(H' ⊔ AddSubgroup.closure (X : Set Γ)) =
      Nat.card H' * Nat.card ↥(AddSubgroup.closure (Y : Set (Γ ⧸ H'))) := by
    rw [natCard_sup_eq_mul_natCard_map, Finset.coe_image, ← AddMonoidHom.map_closure]
  have hlag : Nat.card H' * Nat.card (Γ ⧸ H') = Nat.card Γ := by
    rw [← AddSubgroup.index_eq_card, AddSubgroup.card_mul_index]
  calc Nat.card ↥(H' ⊔ AddSubgroup.closure (X : Set Γ)) *
          Nat.card (nsmulAddMonoidHom (α := Γ ⧸ H') κ).ker
      = Nat.card H' * (Nat.card ↥(AddSubgroup.closure (Y : Set (Γ ⧸ H'))) *
          Nat.card (nsmulAddMonoidHom (α := Γ ⧸ H') κ).ker) := by rw [hsup, mul_assoc]
    _ ≤ Nat.card H' * (Nat.card (Γ ⧸ H') * κ ^ Y.card) :=
        Nat.mul_le_mul_left _ (card_closure_mul_torsion_le (Γ := Γ ⧸ H') hκ Y)
    _ ≤ Nat.card H' * (Nat.card (Γ ⧸ H') * κ ^ X.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hκ Finset.card_image_le))
    _ = Nat.card Γ * κ ^ X.card := by rw [← mul_assoc, hlag]

end Algebra2AndLift

end Papers.arxiv_2512_17790

end
