module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Klanderman, Chloe Lewis, Harlea
   Monson, Koki Shibata, Danika Van Niel, "Characterizing Transfer Systems for Non-Abelian
   Groups", arXiv:2511.13439 (v2), https://arxiv.org/abs/2511.13439v2. Original paper copyright
   (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2511_13439.SmallHasseDiagrams

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Bisaturated Hasse-Path Conjecture and Small-Lattice Verifications ($C_{p^2}, C_{pq}, D_p, A_4$)

This module formalizes the open bisaturated shortest-path conjecture on Hasse diagrams of
$G$-transfer systems, proves its supporting verifications on $C_{p^2}$, $C_{pq}$, and $D_p$, and
exhibits a non-maximizing length-`6` shortest Hasse path on $A_4$ disproving the universal
statement under standard Lean axioms (`Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex`,
arXiv:2511.13439v2, Section 4, lines 1009–1017, 1026–1033, `A_4.tex`).

## Main declarations

- `hassePathBisaturatedCount`, `BisaturatedShortestPathConjecture`,
  `ExistsBisaturatedMaximizingShortestPath`, `isBisaturated_bot`, `isBisaturated_top`,
  `two_le_hassePathBisaturatedCount`, `hassePathBisaturatedCount_le_card`
- `card_isBisaturated_zmod_sq`, `bisaturatedShortestPathConjecture_zmod_sq`
- `card_isBisaturated_zmod_mul`, `hassePathBisaturatedCount_le_three_zmod_mul`,
  `exists_ne_shortestPaths_not_all_bisaturated_zmod_mul`,
  `bisaturatedShortestPathConjecture_zmod_mul`
- `card_isBisaturated_dihedralPrime`, `bisaturatedShortestPathConjecture_dihedralPrime`
- `not_bisaturatedShortestPathConjecture_a4`, `existsBisaturatedMaximizingShortestPath_a4`

## Formalization Notes

None (lines 1028–1030 state an open `\begin{conjecture}` rather than a claimed theorem).
-/

@[expose] public section

namespace Papers.arxiv_2511_13439

open scoped Pointwise
open alternatingGroup

/-! ### 1. Bisaturated Hasse-Path Counting, Conjecture, and Semiprime Criteria -/

/-- For a finite group `G`, the type `TransferSystem G` of $G$-transfer systems is finite. -/
instance TransferSystem.instFinite {G : Type*} [Group G] [Finite G] :
    Finite (TransferSystem G) :=
  Finite.of_injective (fun T : TransferSystem G ↦ T.rel) fun _ _ h ↦ by
    ext K H; exact iff_of_eq (congrFun₂ h K H)

/-- Every Hasse path `f : Fin (n + 1) → α` is strictly monotone. -/
theorem IsHassePath.strictMono {α : Type*} [PartialOrder α] {n : ℕ} {a b : α}
    {f : Fin (n + 1) → α} (hf : IsHassePath a b f) : StrictMono f :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hf.2.2 i).lt

/-- Every Hasse path visits each element of the partial order at most once. -/
theorem IsHassePath.injective {α : Type*} [PartialOrder α] {n : ℕ} {a b : α}
    {f : Fin (n + 1) → α} (hf : IsHassePath a b f) : Function.Injective f :=
  hf.strictMono.injective

/-- Number of vertices along a path `f : Fin (n + 1) → TransferSystem G` whose $G$-transfer
system is bisaturated. -/
noncomputable def hassePathBisaturatedCount {G : Type*} [Group G] {n : ℕ}
    (f : Fin (n + 1) → TransferSystem G) : ℕ :=
  Nat.card {i : Fin (n + 1) // (f i).IsBisaturated}

/-- Definitional equation for `hassePathBisaturatedCount`. -/
theorem hassePathBisaturatedCount_def {G : Type*} [Group G] {n : ℕ}
    (f : Fin (n + 1) → TransferSystem G) :
    hassePathBisaturatedCount f = Nat.card {i : Fin (n + 1) // (f i).IsBisaturated} := rfl

/-- Open conjecture that a shortest Hasse path exists from the trivial to the complete
$G$-transfer system and every shortest Hasse path from `⊥` to `⊤` visits at least as many
bisaturated transfer systems as any Hasse path from `⊥` to `⊤`. -/
def BisaturatedShortestPathConjecture (G : Type*) [Group G] : Prop :=
  (∃ f : Fin (shortestPathLength G + 1) → TransferSystem G,
    IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) f) ∧
  ∀ f : Fin (shortestPathLength G + 1) → TransferSystem G,
    IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) f →
      ∀ (m : ℕ) (g : Fin (m + 1) → TransferSystem G),
        IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) g →
          hassePathBisaturatedCount g ≤ hassePathBisaturatedCount f

/-- Definitional equation for `BisaturatedShortestPathConjecture`. -/
theorem bisaturatedShortestPathConjecture_def (G : Type*) [Group G] :
    BisaturatedShortestPathConjecture G =
      ((∃ f : Fin (shortestPathLength G + 1) → TransferSystem G,
        IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) f) ∧
      ∀ f : Fin (shortestPathLength G + 1) → TransferSystem G,
        IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) f →
          ∀ (m : ℕ) (g : Fin (m + 1) → TransferSystem G),
            IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) g →
              hassePathBisaturatedCount g ≤ hassePathBisaturatedCount f) := rfl

/-- Characterization of `BisaturatedShortestPathConjecture`. -/
@[simp, grind =]
theorem bisaturatedShortestPathConjecture_iff (G : Type*) [Group G] :
    BisaturatedShortestPathConjecture G ↔
      (∃ f : Fin (shortestPathLength G + 1) → TransferSystem G,
        IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) f) ∧
      ∀ f : Fin (shortestPathLength G + 1) → TransferSystem G,
        IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) f →
          ∀ (m : ℕ) (g : Fin (m + 1) → TransferSystem G),
            IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) g →
              hassePathBisaturatedCount g ≤ hassePathBisaturatedCount f := Iff.rfl

/-- Existential variant asserting that some shortest Hasse path from `⊥` to `⊤` maximizes
`hassePathBisaturatedCount` among all Hasse paths from `⊥` to `⊤`. -/
def ExistsBisaturatedMaximizingShortestPath (G : Type*) [Group G] : Prop :=
  ∃ f : Fin (shortestPathLength G + 1) → TransferSystem G,
    IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) f ∧
    ∀ (m : ℕ) (g : Fin (m + 1) → TransferSystem G),
      IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) g →
        hassePathBisaturatedCount g ≤ hassePathBisaturatedCount f

/-- Definitional equation for `ExistsBisaturatedMaximizingShortestPath`. -/
theorem existsBisaturatedMaximizingShortestPath_def (G : Type*) [Group G] :
    ExistsBisaturatedMaximizingShortestPath G =
      (∃ f : Fin (shortestPathLength G + 1) → TransferSystem G,
        IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) f ∧
        ∀ (m : ℕ) (g : Fin (m + 1) → TransferSystem G),
          IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) g →
            hassePathBisaturatedCount g ≤ hassePathBisaturatedCount f) := rfl

/-- Characterization of `ExistsBisaturatedMaximizingShortestPath`. -/
@[simp, grind =]
theorem existsBisaturatedMaximizingShortestPath_iff (G : Type*) [Group G] :
    ExistsBisaturatedMaximizingShortestPath G ↔
      ∃ f : Fin (shortestPathLength G + 1) → TransferSystem G,
        IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) f ∧
        ∀ (m : ℕ) (g : Fin (m + 1) → TransferSystem G),
          IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) g →
            hassePathBisaturatedCount g ≤ hassePathBisaturatedCount f := Iff.rfl

/-- `BisaturatedShortestPathConjecture G` implies `ExistsBisaturatedMaximizingShortestPath G`. -/
theorem BisaturatedShortestPathConjecture.existsBisaturatedMaximizingShortestPath {G : Type*}
    [Group G] (h : BisaturatedShortestPathConjecture G) :
    ExistsBisaturatedMaximizingShortestPath G := by
  obtain ⟨⟨f, hf⟩, hall⟩ := h; exact ⟨f, hf, hall f hf⟩

private lemma isCosaturated_generate_of_snd_eq_top {G : Type*} [Group G] [Finite G]
    {S : Set (Subgroup G × Subgroup G)} (hS : ∀ p ∈ S, p.2 = ⊤) :
    (TransferSystem.generate S).IsCosaturated := by
  rw [TransferSystem.isCosaturated_iff_eq_generate_top]
  refine le_antisymm (TransferSystem.generate_mono fun p hp ↦ ⟨hS p hp, ?_⟩)
    (TransferSystem.generate_le_iff.mpr fun p hp _ ↦ hp.1 ▸ hp.2)
  simpa only [hS p hp] using TransferSystem.rel_generate_of_mem hp (hS p hp ▸ le_top)

/-- The trivial $G$-transfer system `⊥` is bisaturated. -/
theorem isBisaturated_bot {G : Type*} [Group G] : (⊥ : TransferSystem G).IsBisaturated :=
  ⟨TransferSystem.isSaturated_bot, ∅,
    ⟨fun _ hp ↦ hp.elim, TransferSystem.generate_empty, fun _ hp ↦ hp.elim⟩, fun _ hp ↦ hp.elim⟩

/-- For any finite group `G`, the complete $G$-transfer system `⊤` is bisaturated. -/
theorem isBisaturated_top {G : Type*} [Group G] [Finite G] :
    (⊤ : TransferSystem G).IsBisaturated := by
  refine ⟨TransferSystem.isSaturated_top, ?_⟩
  have htop : (⊤ : TransferSystem G) =
      TransferSystem.generate {p : Subgroup G × Subgroup G | p.2 = ⊤} :=
    le_antisymm (fun K H hKH ↦ by
      simpa only [inf_of_le_left hKH] using
        (TransferSystem.generate {p : Subgroup G × Subgroup G | p.2 = ⊤}).restrict
          (TransferSystem.rel_generate_of_mem (p := (K, ⊤)) rfl le_top) (le_top : H ≤ ⊤)) le_top
  exact htop ▸ isCosaturated_generate_of_snd_eq_top fun _ hp ↦ hp

/-- Every Hasse path from `⊥` to `⊤` in `TransferSystem G` for a finite group with `⊥ ≠ ⊤`
passes through at least two bisaturated transfer systems (`⊥` and `⊤`). -/
theorem two_le_hassePathBisaturatedCount {G : Type*} [Group G] [Finite G]
    (hne : (⊥ : TransferSystem G) ≠ ⊤) {n : ℕ} {f : Fin (n + 1) → TransferSystem G}
    (hf : IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) f) :
    2 ≤ hassePathBisaturatedCount f := by
  let emb : Fin 2 → {i : Fin (n + 1) // (f i).IsBisaturated} :=
    ![⟨0, hf.1.symm ▸ isBisaturated_bot⟩, ⟨Fin.last n, hf.2.1.symm ▸ isBisaturated_top⟩]
  refine (Nat.card_fin 2).symm.trans_le (Nat.card_le_card_of_injective emb fun a b hab ↦ ?_)
  have hv : (emb a).1 = (emb b).1 := congrArg Subtype.val hab
  fin_cases a <;> fin_cases b
  exacts [rfl, (hne (hf.1.symm.trans ((congrArg f hv).trans hf.2.1))).elim,
    (hne (hf.1.symm.trans ((congrArg f hv.symm).trans hf.2.1))).elim, rfl]

/-- Any Hasse path in `TransferSystem G` for a finite group `G` visits at most
`Nat.card {T : TransferSystem G // T.IsBisaturated}` bisaturated transfer systems. -/
theorem hassePathBisaturatedCount_le_card {G : Type*} [Group G] [Finite G] {n : ℕ}
    {a b : TransferSystem G} {f : Fin (n + 1) → TransferSystem G} (hf : IsHassePath a b f) :
    hassePathBisaturatedCount f ≤ Nat.card {T : TransferSystem G // T.IsBisaturated} :=
  Nat.card_le_card_of_injective (fun i ↦ ⟨f i.1, i.2⟩) fun _ _ hij ↦
    Subtype.ext (hf.injective (congrArg Subtype.val hij))

private lemma ne_of_rel_of_not_rel {G : Type*} [Group G] {T₁ T₂ : TransferSystem G}
    {K H : Subgroup G} (h₁ : T₁.rel K H) (h₂ : ¬ T₂.rel K H) : T₁ ≠ T₂ :=
  fun h ↦ h₂ (h ▸ h₁)

private lemma card_le_of_forall_mem_range {α β : Type*} {n : ℕ} (v : Fin n → β)
    (f : α → β) (hf : Function.Injective f) (hmem : ∀ x : α, ∃ k : Fin n, f x = v k) :
    Nat.card α ≤ n := by
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective
    (fun x ↦ Classical.choose (hmem x)) fun x y hxy ↦ hf <|
      (Classical.choose_spec (hmem x)).trans
        ((congrArg v hxy).trans (Classical.choose_spec (hmem y)).symm)

private lemma card_subtype_eq_three {α : Type*} {P : α → Prop} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hiff : ∀ x, P x ↔ x = a ∨ x = b ∨ x = c) :
    Nat.card {x : α // P x} = 3 := by
  let enum : Fin 3 → {x : α // P x} :=
    ![⟨a, (hiff a).mpr (Or.inl rfl)⟩, ⟨b, (hiff b).mpr (Or.inr (Or.inl rfl))⟩,
      ⟨c, (hiff c).mpr (Or.inr (Or.inr rfl))⟩]
  refine (Nat.card_congr (Equiv.ofBijective enum ⟨fun i j hij ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩).symm).trans
    (Nat.card_fin 3)
  · have hv := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;>
      simp [enum, hab, hac, hbc, hab.symm, hac.symm, hbc.symm] at hv ⊢
  · rcases (hiff x).mp hx with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

private lemma card_subtype_eq_four {α : Type*} {P : α → Prop} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hiff : ∀ x, P x ↔ x = a ∨ x = b ∨ x = c ∨ x = d) : Nat.card {x : α // P x} = 4 := by
  let enum : Fin 4 → {x : α // P x} :=
    ![⟨a, (hiff a).mpr (Or.inl rfl)⟩, ⟨b, (hiff b).mpr (Or.inr (Or.inl rfl))⟩,
      ⟨c, (hiff c).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩,
      ⟨d, (hiff d).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩]
  refine (Nat.card_congr (Equiv.ofBijective enum ⟨fun i j hij ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩).symm).trans
    (Nat.card_fin 4)
  · have hv := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp [enum, hab, hac, had, hbc, hbd, hcd, hab.symm,
      hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm] at hv ⊢
  · rcases (hiff x).mp hx with rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

private lemma bisaturatedShortestPathConjecture_of_eq {G : Type*} [Group G] {L : ℕ}
    (hL : shortestPathLength G = L) {f₀ : Fin (L + 1) → TransferSystem G}
    (hf₀ : IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) f₀)
    (hmax : ∀ (f : Fin (L + 1) → TransferSystem G),
      IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) f →
        ∀ {m : ℕ} (g : Fin (m + 1) → TransferSystem G),
          IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) g →
            hassePathBisaturatedCount g ≤ hassePathBisaturatedCount f) :
    BisaturatedShortestPathConjecture G := by
  cases hL; exact ⟨⟨f₀, hf₀⟩, fun f hf _ g hg ↦ hmax f hf g hg⟩

private lemma exists_ne_bot_ne_top_bisaturated_of_path {G : Type*} [Group G] [Finite G] {n : ℕ}
    {f : Fin (n + 1) → TransferSystem G}
    (hf : IsHassePath (⊥ : TransferSystem G) (⊤ : TransferSystem G) f)
    {k : Fin (n + 1)} (hk0 : k ≠ 0) (hkl : k ≠ Fin.last n) (hbis : (f k).IsBisaturated) :
    3 ≤ hassePathBisaturatedCount f := by
  let emb : Fin 3 → {i : Fin (n + 1) // (f i).IsBisaturated} :=
    ![⟨0, hf.1.symm ▸ isBisaturated_bot⟩, ⟨k, hbis⟩,
      ⟨Fin.last n, hf.2.1.symm ▸ isBisaturated_top⟩]
  have h0l : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦ by
    have hk_le : k ≤ Fin.last n := Fin.le_last k
    have hk_ge : (0 : Fin (n + 1)) ≤ k := Fin.zero_le k
    exact hk0 (le_antisymm (h ▸ hk_le) hk_ge)
  refine (Nat.card_fin 3).symm.trans_le (Nat.card_le_card_of_injective emb fun a b hab ↦ ?_)
  have hv : (emb a).1 = (emb b).1 := congrArg Subtype.val hab
  fin_cases a <;> fin_cases b <;>
    simp [emb, hk0, hkl, h0l, hk0.symm, hkl.symm, h0l.symm] at hv ⊢

private lemma covBy_of_forall_extra_ge {G : Type*} [Group G] {T₁ T₂ : TransferSystem G}
    (hle : T₁ ≤ T₂) (hne : ∃ A B : Subgroup G, T₂.rel A B ∧ ¬ T₁.rel A B)
    (hgen : ∀ (U : TransferSystem G) ⦃K H : Subgroup G⦄,
      T₁ ≤ U → T₂.rel K H → ¬ T₁.rel K H → U.rel K H → T₂ ≤ U) :
    T₁ ⋖ T₂ := by
  obtain ⟨A, B, hAB₂, hAB₁⟩ := hne
  refine ⟨lt_of_le_of_ne hle fun hEq ↦ hAB₁ (hEq ▸ hAB₂), fun U h₁U hU₂ ↦ ?_⟩
  have hnot : ¬ U ≤ T₁ := h₁U.not_ge
  rw [TransferSystem.le_iff] at hnot; push Not at hnot
  obtain ⟨K, H, hUKH, hnT₁⟩ := hnot
  exact hU₂.not_ge (hgen U h₁U.le (hU₂.le K H hUKH) hnT₁ hUKH)

private lemma eq_bot_and_eq_top_of_lt_of_lt {G : Type*} [Group G] {r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hcard : Nat.card G = r * s)
    {L K H : Subgroup G} (hLK : L < K) (hKH : K < H) : L = ⊥ ∧ H = ⊤ := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ mul_ne_zero hr.ne_zero hs.ne_zero)
  have hcL_pos : 0 < Nat.card L := Nat.card_pos
  have hcLK : Nat.card L < Nat.card K := Subgroup.card_lt_of_lt hLK
  have hcKH : Nat.card K < Nat.card H := Subgroup.card_lt_of_lt hKH
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp (hcard ▸ Subgroup.card_subgroup_dvd_card H)
  have hLK_dvd : Nat.card L ∣ Nat.card K := Subgroup.card_dvd_of_le hLK.le
  have hKH_dvd : Nat.card K ∣ Nat.card H := Subgroup.card_dvd_of_le hKH.le
  have hH_card : Nat.card H = r * s := by
    rcases hr.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
      rcases hs.eq_one_or_self_of_dvd b hb with rfl | rfl
    · omega
    · rw [← hab, one_mul] at hKH_dvd hcKH
      rcases hs.eq_one_or_self_of_dvd _ hKH_dvd with _ | _ <;> omega
    · rw [← hab, mul_one] at hKH_dvd hcKH
      rcases hr.eq_one_or_self_of_dvd _ hKH_dvd with _ | _ <;> omega
    · exact hab.symm
  obtain ⟨c, d, hc, hd, hcd⟩ := Nat.dvd_mul.mp (hH_card ▸ hKH_dvd)
  have hK_prime : (Nat.card K).Prime := by
    rcases hr.eq_one_or_self_of_dvd c hc with rfl | rfl <;>
      rcases hs.eq_one_or_self_of_dvd d hd with rfl | rfl
    exacts [by omega, by rw [← hcd, one_mul]; exact hs, by rw [← hcd, mul_one]; exact hr, by omega]
  exact ⟨(Subgroup.eq_bot_iff_card L).mpr
      ((hK_prime.eq_one_or_self_of_dvd _ hLK_dvd).resolve_right hcLK.ne),
    Subgroup.eq_top_of_card_eq H (hH_card.trans hcard.symm)⟩

private lemma le_iff_of_card_eq_prime_mul_prime {G : Type*} [Group G] {r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hcard : Nat.card G = r * s) {K H : Subgroup G} :
    K ≤ H ↔ K = ⊥ ∨ H = ⊤ ∨ K = H := by
  refine ⟨fun hKH ↦ ?_, fun h ↦ h.elim (· ▸ bot_le) (·.elim (· ▸ le_top) le_of_eq)⟩
  rcases eq_or_ne K ⊥ with rfl | hKb; · exact Or.inl rfl
  rcases eq_or_ne H ⊤ with rfl | hHt; · exact Or.inr (Or.inl rfl)
  rcases hKH.eq_or_lt with rfl | hlt; · exact Or.inr (Or.inr rfl)
  exact (hHt (eq_bot_and_eq_top_of_lt_of_lt hr hs hcard (bot_lt_iff_ne_bot.mpr hKb) hlt).2).elim

private lemma inf_eq_bot_of_ne_of_card_eq_prime_mul_prime {G : Type*} [Group G] {r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hcard : Nat.card G = r * s) {K H : Subgroup G}
    (hKt : K ≠ ⊤) (hHt : H ≠ ⊤) (hne : K ≠ H) : K ⊓ H = ⊥ := by
  rcases (le_iff_of_card_eq_prime_mul_prime hr hs hcard).mp (inf_le_left : K ⊓ H ≤ K) with
    h0 | hK | hEq
  exacts [h0, (hKt hK).elim,
    ((le_iff_of_card_eq_prime_mul_prime hr hs hcard).mp (hEq ▸ inf_le_right : K ≤ H)).elim
      (· ▸ bot_inf_eq H) (·.elim (fun h ↦ (hHt h).elim) fun h ↦ (hne h).elim)]

private lemma isSaturated_iff_of_card_eq_prime_mul_prime {G : Type*} [Group G] {r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hcard : Nat.card G = r * s) (T : TransferSystem G) :
    T.IsSaturated ↔ (T.rel ⊥ ⊤ → T = ⊤) := by
  refine ⟨fun hsat hbt ↦ TransferSystem.eq_top_iff_forall_rel_top.mpr
    fun K ↦ hsat bot_le le_top hbt, fun himp L K H hLK hKH hLH ↦ ?_⟩
  rcases hLK.eq_or_lt with rfl | hLK_lt; · exact hLH
  rcases hKH.eq_or_lt with rfl | hKH_lt; · exact T.refl K
  obtain ⟨rfl, rfl⟩ := eq_bot_and_eq_top_of_lt_of_lt hr hs hcard hLK_lt hKH_lt
  rw [himp hLH]; exact hKH

private lemma not_isCosaturated_of_ne_bot_of_rel_top_eq {G : Type*} [Group G]
    {T : TransferSystem G} (hne : T ≠ ⊥) (htop : ∀ K : Subgroup G, T.rel K ⊤ → K = ⊤) :
    ¬ T.IsCosaturated := by
  rintro ⟨S, hS_min, hS_top⟩
  refine hne (hS_min.2.1.symm.trans (le_antisymm (TransferSystem.generate_le_iff.mpr
    fun p hp hle ↦ ?_) bot_le))
  have hp2 : p.2 = ⊤ := hS_top p hp
  exact (htop p.1 (hp2 ▸ hS_min.2.1 ▸ TransferSystem.rel_generate_of_mem hp hle)).trans hp2.symm

private lemma eq_generate_of_isCosaturated {G : Type*} [Group G] [Finite G]
    {T : TransferSystem G} (hcosat : T.IsCosaturated) {A : Set (Subgroup G)}
    (hA : ∀ K : Subgroup G, T.rel K ⊤ ↔ K = ⊤ ∨ K ∈ A) :
    T = TransferSystem.generate ((fun K ↦ (K, (⊤ : Subgroup G))) '' A) := by
  rw [(TransferSystem.isCosaturated_iff_eq_generate_top T).mp hcosat]
  refine le_antisymm (TransferSystem.generate_le_iff.mpr fun p hp _ ↦ ?_)
    (TransferSystem.generate_le_iff.mpr fun p hp _ ↦ ?_)
  · rcases (hA p.1).mp hp.2 with hp1 | hpA
    · rw [hp1, hp.1]; exact (TransferSystem.generate _).refl ⊤
    · rw [← Prod.eta p, hp.1]; exact TransferSystem.rel_generate_of_mem ⟨p.1, hpA, rfl⟩ le_top
  · obtain ⟨K, hKA, rfl⟩ := hp
    exact TransferSystem.rel_generate_of_mem ⟨rfl, (hA K).mpr (Or.inr hKA)⟩ le_top

private lemma eq_bot_or_eq_top_or_exists_generate_of_isBisaturated {G : Type*} [Group G]
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hcard : Nat.card G = r * s)
    {T : TransferSystem G} (hT : T.IsBisaturated) :
    T = ⊥ ∨ T = ⊤ ∨ ∃ K : Subgroup G, K ≠ ⊥ ∧ K ≠ ⊤ ∧ T.rel K ⊤ ∧ ¬ T.rel ⊥ ⊤ ∧
      T = TransferSystem.generate {(K, ⊤)} := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ mul_ne_zero hr.ne_zero hs.ne_zero)
  by_cases hbt : T.rel ⊥ ⊤
  · exact Or.inr (Or.inl
      ((isSaturated_iff_of_card_eq_prime_mul_prime hr hs hcard T).mp hT.1 hbt))
  · by_cases hex : ∃ K : Subgroup G, K ≠ ⊤ ∧ T.rel K ⊤
    · obtain ⟨K, hKt, hK_rel⟩ := hex
      have hKb : K ≠ ⊥ := fun h ↦ hbt (h ▸ hK_rel)
      have hEq := eq_generate_of_isCosaturated hT.2 (A := {K}) fun X ↦ by
        refine ⟨fun hX ↦ ?_,
          fun hX ↦ hX.elim (· ▸ T.refl ⊤) fun hXK ↦ (Set.mem_singleton_iff.mp hXK) ▸ hK_rel⟩
        by_cases hXt : X = ⊤; · exact Or.inl hXt
        refine Or.inr (Set.mem_singleton_iff.mpr (by_contra fun hXK ↦ hbt ?_))
        have hinf := inf_eq_bot_of_ne_of_card_eq_prime_mul_prime hr hs hcard hKt hXt (Ne.symm hXK)
        exact T.trans (by simpa only [hinf] using T.restrict hK_rel (le_top : X ≤ ⊤)) hX
      rw [Set.image_singleton] at hEq
      exact Or.inr (Or.inr ⟨K, hKb, hKt, hK_rel, hbt, hEq⟩)
    · push Not at hex
      exact Or.inl (by_contra fun hne ↦
        not_isCosaturated_of_ne_bot_of_rel_top_eq hne
          (fun K hK ↦ by_contra fun hKt ↦ hex K hKt hK) hT.2)

/-! ### 2. Unified Semiprime-Diamond Transfer Systems and Length-`4` Hasse Paths -/

private def semiprimeWingBisatTS {G : Type*} [Group G] {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hcard : Nat.card G = r * s) (A : Subgroup G) [hN : A.Normal] (hAt : A ≠ ⊤)
    (P : Subgroup G → Prop) (hPb : ¬ P ⊥) (hPA : ¬ P A) (hPt : ¬ P ⊤)
    (hP_conj : ∀ (g : G) {H : Subgroup G}, P H → P (ConjAct.toConjAct g • H))
    (hcases : ∀ H : Subgroup G, H = ⊥ ∨ H = A ∨ P H ∨ H = ⊤) : TransferSystem G where
  rel K H := K = H ∨ (K = A ∧ H = ⊤) ∨ (K = ⊥ ∧ P H)
  le_of_rel := by rintro K H (rfl | ⟨rfl, rfl⟩ | ⟨rfl, _⟩) <;> simp
  refl _ := Or.inl rfl
  trans := by
    rintro L K H (rfl | ⟨rfl, rfl⟩ | ⟨rfl, hPK⟩) (rfl | ⟨hK, rfl⟩ | ⟨hK, hPH⟩)
    exacts [Or.inl rfl, Or.inr (Or.inl ⟨hK, rfl⟩), Or.inr (Or.inr ⟨hK, hPH⟩),
      Or.inr (Or.inl ⟨rfl, rfl⟩), (hAt hK.symm).elim,
      (hAt ((le_bot_iff.mp (hK ▸ (le_top : L ≤ ⊤))).trans hK.symm)).elim,
      Or.inr (Or.inr ⟨rfl, hPK⟩), (by subst hK; exact (hPA hPK).elim),
      (by subst hK; exact (hPb hPK).elim)]
  restrict := by
    rintro K H L (rfl | ⟨rfl, rfl⟩ | ⟨rfl, hPH⟩) hLH
    · exact Or.inl (inf_of_le_right hLH)
    · rcases hcases L with rfl | rfl | hPL | rfl
      exacts [Or.inl (by simp), Or.inl (by simp),
        (inf_eq_bot_of_ne_of_card_eq_prime_mul_prime hr hs hcard hAt
          (fun h ↦ hPt (h ▸ hPL)) (fun h ↦ hPA (h ▸ hPL))) ▸ Or.inr (Or.inr ⟨rfl, hPL⟩),
        Or.inr (Or.inl ⟨by simp, rfl⟩)]
    · rcases (le_iff_of_card_eq_prime_mul_prime hr hs hcard).mp hLH with rfl | hH | rfl
      exacts [Or.inl (by simp), (hPt (hH ▸ hPH)).elim, Or.inr (Or.inr ⟨by simp, hPH⟩)]
  conj {_ _} g h := by
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, hPH⟩
    exacts [Or.inl rfl,
      by rw [hN.conjAct, Subgroup.Normal.conjAct inferInstance]; exact Or.inr (Or.inl ⟨rfl, rfl⟩),
      Or.inr (Or.inr ⟨Subgroup.smul_bot _, hP_conj g hPH⟩)]

private lemma rel_top_semiprimeWingBisatTS {G : Type*} [Group G] {r s : ℕ}
    {hr : r.Prime} {hs : s.Prime} {hcard : Nat.card G = r * s} {A : Subgroup G} [A.Normal]
    {hAt : A ≠ ⊤} {P : Subgroup G → Prop} {hPb : ¬ P ⊥} {hPA : ¬ P A} {hPt : ¬ P ⊤}
    {hP_conj : ∀ (g : G) {H : Subgroup G}, P H → P (ConjAct.toConjAct g • H)}
    {hcases : ∀ H : Subgroup G, H = ⊥ ∨ H = A ∨ P H ∨ H = ⊤} (K : Subgroup G) :
    (semiprimeWingBisatTS hr hs hcard A hAt P hPb hPA hPt hP_conj hcases).rel K ⊤ ↔
      K = ⊤ ∨ K = A :=
  ⟨fun h ↦ h.elim Or.inl (·.elim (fun h ↦ Or.inr h.1) fun h ↦ (hPt h.2).elim),
    fun h ↦ h.elim (fun h ↦ Or.inl h) fun h ↦ Or.inr (Or.inl ⟨h, rfl⟩)⟩

private lemma semiprimeWingBisatTS_ne_bounds {G : Type*} [Group G] {r s : ℕ}
    {hr : r.Prime} {hs : s.Prime} {hcard : Nat.card G = r * s} {A : Subgroup G} [A.Normal]
    (hAb : A ≠ ⊥) {hAt : A ≠ ⊤} {P : Subgroup G → Prop} {hPb : ¬ P ⊥} {hPA : ¬ P A}
    {hPt : ¬ P ⊤} {hP_conj : ∀ (g : G) {H : Subgroup G}, P H → P (ConjAct.toConjAct g • H)}
    {hcases : ∀ H : Subgroup G, H = ⊥ ∨ H = A ∨ P H ∨ H = ⊤} :
    let T := semiprimeWingBisatTS hr hs hcard A hAt P hPb hPA hPt hP_conj hcases
    (⊥ : TransferSystem G) ≠ T ∧ (⊥ : TransferSystem G) ≠ ⊤ ∧ T ≠ ⊤ := by
  have htb : (⊤ : Subgroup G) ≠ ⊥ := fun h ↦ hAb (le_bot_iff.mp (h ▸ le_top))
  refine ⟨(ne_of_rel_of_not_rel (T₂ := ⊥) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hAt).symm,
    (ne_of_rel_of_not_rel (T₁ := ⊤) (T₂ := ⊥) (le_top : A ≤ ⊤) hAt).symm,
    (ne_of_rel_of_not_rel (T₁ := ⊤) (bot_le : (⊥ : Subgroup G) ≤ ⊤) fun h ↦ ?_).symm⟩
  exact ((rel_top_semiprimeWingBisatTS ⊥).mp h).elim (fun h0 ↦ htb h0.symm) fun h0 ↦ hAb h0.symm

private lemma semiprimeWingBisatTS_eq_generate {G : Type*} [Group G] {r s : ℕ}
    {hr : r.Prime} {hs : s.Prime} {hcard : Nat.card G = r * s} {A : Subgroup G} [A.Normal]
    {hAt : A ≠ ⊤} {P : Subgroup G → Prop} {hPb : ¬ P ⊥} {hPA : ¬ P A} {hPt : ¬ P ⊤}
    {hP_conj : ∀ (g : G) {H : Subgroup G}, P H → P (ConjAct.toConjAct g • H)}
    {hcases : ∀ H : Subgroup G, H = ⊥ ∨ H = A ∨ P H ∨ H = ⊤} :
    semiprimeWingBisatTS hr hs hcard A hAt P hPb hPA hPt hP_conj hcases =
      TransferSystem.generate {(A, ⊤)} := by
  refine le_antisymm (fun K H hrel ↦ ?_)
    (TransferSystem.generate_le_iff.mpr fun _ hp _ ↦
      (Set.mem_singleton_iff.mp hp) ▸ Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hA_top : (TransferSystem.generate {(A, (⊤ : Subgroup G))}).rel A ⊤ :=
    TransferSystem.rel_generate_of_mem (Set.mem_singleton _) le_top
  rcases hrel with rfl | ⟨rfl, rfl⟩ | ⟨rfl, hPH⟩
  · exact (TransferSystem.generate _).refl K
  · exact hA_top
  · have hinf := inf_eq_bot_of_ne_of_card_eq_prime_mul_prime hr hs hcard hAt
      (fun h ↦ hPt (h ▸ hPH)) (fun h ↦ hPA (h ▸ hPH))
    simpa only [hinf] using (TransferSystem.generate {(A, ⊤)}).restrict hA_top (le_top : H ≤ ⊤)

private lemma isBisaturated_semiprimeWingBisatTS {G : Type*} [Group G] {r s : ℕ}
    {hr : r.Prime} {hs : s.Prime} {hcard : Nat.card G = r * s} {A : Subgroup G} [A.Normal]
    (hAb : A ≠ ⊥) {hAt : A ≠ ⊤} {P : Subgroup G → Prop} {hPb : ¬ P ⊥} {hPA : ¬ P A}
    {hPt : ¬ P ⊤} {hP_conj : ∀ (g : G) {H : Subgroup G}, P H → P (ConjAct.toConjAct g • H)}
    {hcases : ∀ H : Subgroup G, H = ⊥ ∨ H = A ∨ P H ∨ H = ⊤} :
    (semiprimeWingBisatTS hr hs hcard A hAt P hPb hPA hPt hP_conj hcases).IsBisaturated := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ mul_ne_zero hr.ne_zero hs.ne_zero)
  have htb : (⊤ : Subgroup G) ≠ ⊥ := fun h ↦ hAb (le_bot_iff.mp (h ▸ le_top))
  refine ⟨(isSaturated_iff_of_card_eq_prime_mul_prime hr hs hcard _).mpr fun hbt ↦
    (((rel_top_semiprimeWingBisatTS ⊥).mp hbt).elim
      (fun h ↦ (htb h.symm).elim) fun h ↦ (hAb h.symm).elim), ?_⟩
  rw [semiprimeWingBisatTS_eq_generate]
  exact isCosaturated_generate_of_snd_eq_top fun _ hp ↦
    congrArg Prod.snd (Set.mem_singleton_iff.mp hp)

private def semiprimeBotOrbitTS {G : Type*} [Group G] {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hcard : Nat.card G = r * s) (P : Subgroup G → Prop) (hPb : ¬ P ⊥) (hPt : ¬ P ⊤)
    (hP_conj : ∀ (g : G) {H : Subgroup G}, P H → P (ConjAct.toConjAct g • H)) :
    TransferSystem G where
  rel K H := K = H ∨ (K = ⊥ ∧ P H)
  le_of_rel := by rintro K H (rfl | ⟨rfl, _⟩) <;> simp
  refl _ := Or.inl rfl
  trans := by
    rintro L K H (rfl | ⟨rfl, hPK⟩) (rfl | ⟨hK, hPH⟩)
    exacts [Or.inl rfl, Or.inr ⟨hK, hPH⟩, Or.inr ⟨rfl, hPK⟩, (by subst hK; exact (hPb hPK).elim)]
  restrict := by
    rintro K H L (rfl | ⟨rfl, hPH⟩) hLH
    · exact Or.inl (inf_of_le_right hLH)
    · rcases (le_iff_of_card_eq_prime_mul_prime hr hs hcard).mp hLH with rfl | hH | rfl
      exacts [Or.inl (by simp), (hPt (hH ▸ hPH)).elim, Or.inr ⟨by simp, hPH⟩]
  conj {_ _} g h := by
    rcases h with rfl | ⟨rfl, hPH⟩
    exacts [Or.inl rfl, Or.inr ⟨Subgroup.smul_bot _, hP_conj g hPH⟩]

private def semiprimeCoatomTS {G : Type*} [Group G] {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hcard : Nat.card G = r * s) (P : Subgroup G → Prop) (hPb : ¬ P ⊥) (hPt : ¬ P ⊤)
    (hP_conj : ∀ (g : G) {H : Subgroup G}, P H → P (ConjAct.toConjAct g • H)) :
    TransferSystem G where
  rel K H := K ≤ H ∧ ¬ (P K ∧ H = ⊤)
  le_of_rel h := h.1
  refl H := ⟨le_rfl, fun ⟨hPH, hH⟩ ↦ hPt (hH ▸ hPH)⟩
  trans := fun {L K H} ⟨hLK, hn1⟩ ⟨hKH, hn2⟩ ↦ ⟨hLK.trans hKH, fun ⟨hPL, hH⟩ ↦ by
    subst hH
    rcases (le_iff_of_card_eq_prime_mul_prime hr hs hcard).mp hLK with rfl | rfl | rfl
    exacts [hPb hPL, hn1 ⟨hPL, rfl⟩, hn2 ⟨hPL, rfl⟩]⟩
  restrict := fun {_ H L} ⟨_, hn⟩ hLH ↦ ⟨inf_le_right, fun ⟨hinf, hL⟩ ↦ by
    subst hL; exact hn ⟨by simpa using hinf, top_unique hLH⟩⟩
  conj {_ _} g h :=
    ⟨Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr h.1, fun ⟨hPK, htop⟩ ↦ h.2
      ⟨by simpa using hP_conj g⁻¹ hPK,
        by simpa [Subgroup.Normal.conjAct inferInstance] using
          congrArg (ConjAct.toConjAct g⁻¹ • ·) htop⟩⟩

private noncomputable def semiprimeDiamondPath {G : Type*} [Group G] {r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hcard : Nat.card G = r * s) (A B₀ : Subgroup G) [A.Normal]
    (hAb : A ≠ ⊥) (hAt : A ≠ ⊤) (P : Subgroup G → Prop) (hPB₀ : P B₀) (hPb : ¬ P ⊥)
    (hPA : ¬ P A) (hPt : ¬ P ⊤)
    (hP_conj : ∀ (g : G) {H : Subgroup G}, P H → P (ConjAct.toConjAct g • H))
    (hP_orb : ∀ {K H : Subgroup G}, P K → P H → ∃ g : G, ConjAct.toConjAct g • K = H)
    (hcases : ∀ H : Subgroup G, H = ⊥ ∨ H = A ∨ P H ∨ H = ⊤) :
    {f : Fin 5 → TransferSystem G //
      IsHassePath (⊥ : TransferSystem G) ⊤ f ∧ hassePathBisaturatedCount f = 3 ∧
        f 1 = semiprimeBotOrbitTS hr hs hcard P hPb hPt hP_conj} := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ mul_ne_zero hr.ne_zero hs.ne_zero)
  have htb : (⊤ : Subgroup G) ≠ ⊥ := fun h ↦ hAb (le_bot_iff.mp (h ▸ le_top))
  have hB₀b : B₀ ≠ ⊥ := fun h ↦ hPb (h ▸ hPB₀)
  let T1 := semiprimeBotOrbitTS hr hs hcard P hPb hPt hP_conj
  let T2 := semiprimeWingBisatTS hr hs hcard A hAt P hPb hPA hPt hP_conj hcases
  let T3 := semiprimeCoatomTS hr hs hcard P hPb hPt hP_conj
  let f : Fin 5 → TransferSystem G := ![⊥, T1, T2, T3, ⊤]
  have hcov0 : f 0 ⋖ f 1 :=
    covBy_of_forall_extra_ge bot_le ⟨⊥, B₀, Or.inr ⟨rfl, hPB₀⟩, hB₀b.symm⟩
      fun U K H _ h1 h0 hU X Y hXY ↦ by
        rcases h1 with rfl | ⟨rfl, hPH⟩; · exact (h0 rfl).elim
        rcases hXY with rfl | ⟨rfl, hPY⟩; · exact U.refl X
        obtain ⟨g, hg⟩ := hP_orb hPH hPY; simpa [hg, Subgroup.smul_bot] using U.conj g hU
  have hcov1 : f 1 ⋖ f 2 :=
    covBy_of_forall_extra_ge (fun _ _ h ↦ h.elim Or.inl (Or.inr ∘ Or.inr))
      ⟨A, ⊤, Or.inr (Or.inl ⟨rfl, rfl⟩), fun h ↦ h.elim hAt fun ⟨h0, _⟩ ↦ hAb h0⟩
      fun U K H h1U h2 h1 hU X Y hXY ↦ by
        rcases h2 with rfl | ⟨rfl, rfl⟩ | hP
        · exact (h1 (Or.inl rfl)).elim
        · rcases hXY with rfl | ⟨rfl, rfl⟩ | hPY; exacts [U.refl X, hU, h1U _ _ (Or.inr hPY)]
        · exact (h1 (Or.inr hP)).elim
  have h23_le : T2 ≤ T3 := fun K H h ↦ by
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, hPH⟩
    exacts [T3.refl K, ⟨le_top, fun ⟨h, _⟩ ↦ hPA h⟩, ⟨bot_le, fun ⟨h, _⟩ ↦ hPb h⟩]
  have hcov2 : f 2 ⋖ f 3 :=
    covBy_of_forall_extra_ge h23_le
      ⟨⊥, ⊤, ⟨bot_le, fun ⟨h, _⟩ ↦ hPb h⟩, fun (h : T2.rel ⊥ ⊤) ↦
        ((rel_top_semiprimeWingBisatTS ⊥).mp h).elim (htb ∘ Eq.symm) (hAb ∘ Eq.symm)⟩
      fun U K H h2U (h3 : T3.rel K H) h2 hU X Y (hXY3 : T3.rel X Y) ↦ by
        have hA_top : U.rel A ⊤ := h2U _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hbt : U.rel ⊥ ⊤ := by
          rcases (le_iff_of_card_eq_prime_mul_prime hr hs hcard).mp h3.1 with rfl | rfl | rfl
          · rcases hcases H with rfl | rfl | hPH | rfl
            exacts [(h2 (Or.inl rfl)).elim, U.trans hU hA_top,
              (h2 (Or.inr (Or.inr ⟨rfl, hPH⟩))).elim, hU]
          · rcases hcases K with rfl | rfl | hPK | rfl
            exacts [hU, (h2 (Or.inr (Or.inl ⟨rfl, rfl⟩))).elim, (h3.2 ⟨hPK, rfl⟩).elim,
              (h2 (Or.inl rfl)).elim]
          · exact (h2 (Or.inl rfl)).elim
        rcases (le_iff_of_card_eq_prime_mul_prime hr hs hcard).mp hXY3.1 with rfl | rfl | rfl
        · simpa only [bot_inf_eq] using U.restrict hbt (le_top : Y ≤ ⊤)
        · rcases hcases X with rfl | rfl | hPX | rfl
          exacts [hbt, hA_top, (hXY3.2 ⟨hPX, rfl⟩).elim, U.refl ⊤]
        · exact U.refl X
  have hcov3 : f 3 ⋖ f 4 :=
    covBy_of_forall_extra_ge le_top ⟨B₀, ⊤, le_top, fun (h : T3.rel B₀ ⊤) ↦ h.2 ⟨hPB₀, rfl⟩⟩
      fun U K H h3U h4 (h3 : ¬ T3.rel K H) hU X Y hXY ↦ by
        by_cases hPX : P X ∧ Y = ⊤
        · have hPK : P K ∧ H = ⊤ := by_contra fun hn ↦ h3 ⟨h4, hn⟩
          obtain ⟨g, hg⟩ := hP_orb hPK.1 hPX.1
          have hc := U.conj g (hPK.2 ▸ hU)
          rwa [hg, Subgroup.Normal.conjAct inferInstance, ← hPX.2] at hc
        · exact h3U _ _ ⟨hXY, hPX⟩
  have hf : IsHassePath (⊥ : TransferSystem G) ⊤ f :=
    ⟨rfl, rfl, fun i ↦ by fin_cases i; exacts [hcov0, hcov1, hcov2, hcov3]⟩
  have h1_nb : ¬ T1.IsBisaturated := fun hb ↦
    not_isCosaturated_of_ne_bot_of_rel_top_eq
      (ne_of_rel_of_not_rel (T₂ := ⊥) (Or.inr ⟨rfl, hPB₀⟩ : T1.rel ⊥ B₀) hB₀b.symm)
      (fun K (hK : T1.rel K ⊤) ↦ hK.elim id fun ⟨_, htop⟩ ↦ (hPt htop).elim) hb.2
  have h3_nb : ¬ T3.IsBisaturated := fun hb ↦ by
    have htop3 : T3 = ⊤ :=
      (isSaturated_iff_of_card_eq_prime_mul_prime hr hs hcard T3).mp hb.1
        ⟨bot_le, fun ⟨h, _⟩ ↦ hPb h⟩
    exact (htop3.symm ▸ (le_top : (⊤ : TransferSystem G).rel B₀ ⊤) : T3.rel B₀ ⊤).2 ⟨hPB₀, rfl⟩
  have h2_b : T2.IsBisaturated := isBisaturated_semiprimeWingBisatTS hAb
  have hcount : hassePathBisaturatedCount f = 3 :=
    card_subtype_eq_three (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 4)
      (by decide) fun i ↦ by
      fin_cases i
      exacts [iff_of_true isBisaturated_bot (Or.inl rfl), iff_of_false h1_nb (by decide),
        iff_of_true h2_b (Or.inr (Or.inl rfl)),
        iff_of_false h3_nb (by decide), iff_of_true isBisaturated_top (Or.inr (Or.inr rfl))]
  exact ⟨f, hf, hcount, rfl⟩

/-! ### 3. Cyclic Prime-Square Group $C_{p^2}$ -/

private def zmodSqMidSubgroup (p : ℕ) : Subgroup (Multiplicative (ZMod (p ^ 2))) :=
  Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))

private lemma zmodSq_subgroups {p : ℕ} (hp : p.Prime) :
    let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    Nat.card (Multiplicative (ZMod (p ^ 2))) = p * p ∧
      zmodSqMidSubgroup p ≠ ⊥ ∧ zmodSqMidSubgroup p ≠ ⊤ ∧
      ∀ H : Subgroup (Multiplicative (ZMod (p ^ 2))),
        H = ⊥ ∨ H = zmodSqMidSubgroup p ∨ False ∨ H = ⊤ := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hG : Nat.card (Multiplicative (ZMod (p ^ 2))) = p ^ 2 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)
  have hM : Nat.card (zmodSqMidSubgroup p) = p := by
    rw [zmodSqMidSubgroup, Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf,
      ZMod.addOrderOf_coe p (pow_ne_zero 2 hp.ne_zero), sq, Nat.gcd_eq_right (dvd_mul_left p p),
      Nat.mul_div_cancel p hp.pos]
  refine ⟨hG.trans (sq p),
    fun h ↦ hp.ne_one (by rw [← hM, h, Subgroup.card_bot]),
    fun h ↦ ((Nat.lt_mul_iff_one_lt_right hp.pos).mpr hp.one_lt).ne
      (hM.symm.trans (by rw [h, Subgroup.card_top, hG, sq])), fun H ↦ ?_⟩
  rcases TauCeti.subgroup_eq_bot_or_eq_or_eq_top_of_card_eq_prime_sq hp hG _ hM H with
    rfl | rfl | rfl
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))]

private abbrev zmodSqMidTS {p : ℕ} (hp : p.Prime) :
    TransferSystem (Multiplicative (ZMod (p ^ 2))) :=
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let d := zmodSq_subgroups hp
  semiprimeWingBisatTS hp hp d.1 (zmodSqMidSubgroup p) d.2.2.1 (fun _ ↦ False) id id id
    (fun _ {_} h ↦ h) d.2.2.2

private lemma isBisaturated_zmodSq_iff {p : ℕ} (hp : p.Prime)
    (T : TransferSystem (Multiplicative (ZMod (p ^ 2)))) :
    T.IsBisaturated ↔ T = ⊥ ∨ T = zmodSqMidTS hp ∨ T = ⊤ := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨hG, hMb, hMt, hcases⟩ := zmodSq_subgroups hp
  refine ⟨fun hT ↦ ?_, fun h ↦ h.elim (· ▸ isBisaturated_bot)
    (·.elim (· ▸ isBisaturated_semiprimeWingBisatTS hMb) (· ▸ isBisaturated_top))⟩
  rcases eq_bot_or_eq_top_or_exists_generate_of_isBisaturated hp hp hG hT with
    rfl | rfl | ⟨K, hKb, hKt, _, _, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · rcases hcases K with rfl | rfl | hF | rfl
    exacts [(hKb rfl).elim, Or.inr (Or.inl semiprimeWingBisatTS_eq_generate.symm),
      hF.elim, (hKt rfl).elim]

/-- For any prime `p`, `Multiplicative (ZMod (p ^ 2))` has `3` bisaturated transfer systems. -/
theorem card_isBisaturated_zmod_sq {p : ℕ} (hp : p.Prime) :
    Nat.card {T : TransferSystem (Multiplicative (ZMod (p ^ 2))) // T.IsBisaturated} = 3 := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨h01, h02, h12⟩ := semiprimeWingBisatTS_ne_bounds (zmodSq_subgroups hp).2.1
    (hAt := (zmodSq_subgroups hp).2.2.1) (P := fun _ ↦ False) (hPb := id) (hPA := id)
    (hPt := id) (hP_conj := fun _ {_} h ↦ h) (hcases := (zmodSq_subgroups hp).2.2.2)
  exact card_subtype_eq_three h01 h02 h12 (isBisaturated_zmodSq_iff hp)

/-- `BisaturatedShortestPathConjecture` holds for `Multiplicative (ZMod (p ^ 2))` for every
prime `p`. -/
theorem bisaturatedShortestPathConjecture_zmod_sq {p : ℕ} (hp : p.Prime) :
    BisaturatedShortestPathConjecture (Multiplicative (ZMod (p ^ 2))) := by
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨hG, hMb, hMt, hcases⟩ := zmodSq_subgroups hp
  have htb : (⊤ : Subgroup (Multiplicative (ZMod (p ^ 2)))) ≠ ⊥ :=
    fun h ↦ hMb (le_bot_iff.mp (h ▸ le_top))
  let f : Fin 3 → TransferSystem (Multiplicative (ZMod (p ^ 2))) := ![⊥, zmodSqMidTS hp, ⊤]
  have hcov0 : f 0 ⋖ f 1 :=
    covBy_of_forall_extra_ge bot_le
      ⟨zmodSqMidSubgroup p, ⊤, Or.inr (Or.inl ⟨rfl, rfl⟩), hMt⟩
      fun U K H _ h2 h1 hU X Y hXY ↦ by
        rcases h2 with rfl | ⟨rfl, rfl⟩ | ⟨_, hF⟩
        · exact (h1 rfl).elim
        · rcases hXY with rfl | ⟨rfl, rfl⟩ | ⟨_, hF⟩; exacts [U.refl X, hU, hF.elim]
        · exact hF.elim
  have hcov1 : f 1 ⋖ f 2 :=
    covBy_of_forall_extra_ge le_top
      ⟨⊥, ⊤, bot_le, fun (h : (zmodSqMidTS hp).rel ⊥ ⊤) ↦
        ((rel_top_semiprimeWingBisatTS ⊥).mp h).elim (htb ∘ Eq.symm) (hMb ∘ Eq.symm)⟩
      fun U K H h1U h2 h1 hU ↦ by
        have hM_top : U.rel (zmodSqMidSubgroup p) ⊤ := h1U _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hbt : U.rel ⊥ ⊤ := by
          rcases (le_iff_of_card_eq_prime_mul_prime hp hp hG).mp h2 with rfl | rfl | rfl
          · rcases hcases H with rfl | rfl | hF | rfl
            exacts [(h1 (Or.inl rfl)).elim, U.trans hU hM_top, hF.elim, hU]
          · rcases hcases K with rfl | rfl | hF | rfl
            exacts [hU, (h1 (Or.inr (Or.inl ⟨rfl, rfl⟩))).elim, hF.elim, (h1 (Or.inl rfl)).elim]
          · exact (h1 (Or.inl rfl)).elim
        have htopU : U = ⊤ := TransferSystem.eq_top_iff_forall_rel_top.mpr fun X ↦ by
          rcases hcases X with rfl | rfl | hF | rfl
          exacts [hbt, hM_top, hF.elim, U.refl ⊤]
        exact htopU ▸ le_rfl
  have hf : IsHassePath (⊥ : TransferSystem _) ⊤ f :=
    ⟨rfl, rfl, fun i ↦ by fin_cases i; exacts [hcov0, hcov1]⟩
  have hcount : hassePathBisaturatedCount f = 3 :=
    (Nat.card_congr (Equiv.subtypeUnivEquiv fun i ↦ by
      fin_cases i
      exacts [isBisaturated_bot, (isBisaturated_zmodSq_iff hp _).mpr (Or.inr (Or.inl rfl)),
        isBisaturated_top])).trans (Nat.card_fin 3)
  refine bisaturatedShortestPathConjecture_of_eq (shortestPathLength_zmod_sq hp) hf
    fun f' hf' _ g hg ↦ ?_
  have h1_eq : f' 1 = zmodSqMidTS hp :=
    (zmodSq_shortestPath_step_one hp hf').trans semiprimeWingBisatTS_eq_generate.symm
  have h3_le : 3 ≤ hassePathBisaturatedCount f' :=
    exists_ne_bot_ne_top_bisaturated_of_path hf' (by decide : (1 : Fin 3) ≠ 0) (by decide)
      (h1_eq ▸ (isBisaturated_zmodSq_iff hp _).mpr (Or.inr (Or.inl rfl)))
  exact (hassePathBisaturatedCount_le_card hg).trans
    ((card_isBisaturated_zmod_sq hp).trans_le h3_le)

/-! ### 4. Cyclic Semiprime Group $C_{pq}$ (`4` Bisaturated Systems, Max `3` per Hasse Path) -/

private lemma zmodMul_subgroups {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
    Nat.card (Multiplicative (ZMod (p * q))) = p * q ∧
      cpqLeftSubgroup p q ≠ ⊥ ∧ cpqRightSubgroup p q ≠ ⊥ ∧
      cpqLeftSubgroup p q ≠ ⊤ ∧ cpqRightSubgroup p q ≠ ⊤ ∧
      cpqLeftSubgroup p q ≠ cpqRightSubgroup p q ∧
      ∀ H : Subgroup (Multiplicative (ZMod (p * q))),
        H = ⊥ ∨ H = cpqLeftSubgroup p q ∨ H = cpqRightSubgroup p q ∨ H = ⊤ := by
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hG : Nat.card (Multiplicative (ZMod (p * q))) = p * q :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)
  have hL := card_cpqLeftSubgroup hp.pos hq.pos
  have hR := card_cpqRightSubgroup hp.pos hq.pos
  refine ⟨hG, fun h ↦ hp.ne_one (by rw [← hL, h, Subgroup.card_bot]),
    fun h ↦ hq.ne_one (by rw [← hR, h, Subgroup.card_bot]),
    fun h ↦ ((Nat.lt_mul_iff_one_lt_right hp.pos).mpr hq.one_lt).ne
      (by rw [← hG, ← Subgroup.card_top, ← h, hL]),
    fun h ↦ ((Nat.lt_mul_iff_one_lt_left hq.pos).mpr hp.one_lt).ne
      (by rw [← hG, ← Subgroup.card_top, ← h, hR]),
    fun h ↦ hpq (by rw [← hL, h, hR]), fun H ↦ ?_⟩
  obtain ⟨d₁, d₂, hd₁, hd₂, hmul⟩ := Nat.dvd_mul.mp (hG ▸ Subgroup.card_subgroup_dvd_card H)
  rcases hp.eq_one_or_self_of_dvd d₁ hd₁ with rfl | rfl <;>
    rcases hq.eq_one_or_self_of_dvd d₂ hd₂ with rfl | rfl
  exacts [Or.inl ((Subgroup.eq_bot_iff_card H).mpr (by simpa using hmul.symm)),
    Or.inr (Or.inr (Or.inl (IsCyclic.subgroup_eq_iff_card_eq.mpr
      (by rw [← hmul, one_mul, hR])))),
    Or.inr (Or.inl (IsCyclic.subgroup_eq_iff_card_eq.mpr (by rw [← hmul, mul_one, hL]))),
    Or.inr (Or.inr (Or.inr (Subgroup.eq_top_of_card_eq _ (by rw [← hmul, hG]))))]

private abbrev cpqLeftBisatTS {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    TransferSystem (Multiplicative (ZMod (p * q))) :=
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  let d := zmodMul_subgroups hp hq hpq
  semiprimeWingBisatTS hp hq d.1 (cpqLeftSubgroup p q) d.2.2.2.1 (· = cpqRightSubgroup p q)
    d.2.2.1.symm d.2.2.2.2.2.1 (fun h ↦ d.2.2.2.2.1 h.symm)
    (fun _ {_} h ↦ by rwa [Subgroup.Normal.conjAct inferInstance]) d.2.2.2.2.2.2

private abbrev cpqRightBisatTS {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    TransferSystem (Multiplicative (ZMod (p * q))) :=
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  let d := zmodMul_subgroups hp hq hpq
  semiprimeWingBisatTS hp hq d.1 (cpqRightSubgroup p q) d.2.2.2.2.1 (· = cpqLeftSubgroup p q)
    d.2.1.symm d.2.2.2.2.2.1.symm (fun h ↦ d.2.2.2.1 h.symm)
    (fun _ {_} h ↦ by rwa [Subgroup.Normal.conjAct inferInstance]) fun H ↦ by
      rcases d.2.2.2.2.2.2 H with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl),
        Or.inr (Or.inr (Or.inr rfl))]

private lemma isBisaturated_zmodMul_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (T : TransferSystem (Multiplicative (ZMod (p * q)))) :
    T.IsBisaturated ↔
      T = ⊥ ∨ T = cpqLeftBisatTS hp hq hpq ∨ T = cpqRightBisatTS hp hq hpq ∨ T = ⊤ := by
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨hG, hLb, hRb, _, _, _, hcases⟩ := zmodMul_subgroups hp hq hpq
  refine ⟨fun hT ↦ ?_, ?_⟩
  · rcases eq_bot_or_eq_top_or_exists_generate_of_isBisaturated hp hq hG hT with
      rfl | rfl | ⟨K, hKb, hKt, _, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
    · rcases hcases K with rfl | rfl | rfl | rfl
      exacts [(hKb rfl).elim, Or.inr (Or.inl semiprimeWingBisatTS_eq_generate.symm),
        Or.inr (Or.inr (Or.inl semiprimeWingBisatTS_eq_generate.symm)), (hKt rfl).elim]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [isBisaturated_bot, isBisaturated_semiprimeWingBisatTS hLb,
      isBisaturated_semiprimeWingBisatTS hRb, isBisaturated_top]

/-- For distinct primes `p ≠ q`, `Multiplicative (ZMod (p * q))` has `4` bisaturated transfer
systems (`⊥`, `generate {(C_p, ⊤)}`, `generate {(C_q, ⊤)}`, and `⊤`). -/
theorem card_isBisaturated_zmod_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Nat.card {T : TransferSystem (Multiplicative (ZMod (p * q))) // T.IsBisaturated} = 4 := by
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨_, hLb, hRb, hLt, _, hLR, _⟩ := zmodMul_subgroups hp hq hpq
  obtain ⟨h01, h03, h13⟩ := semiprimeWingBisatTS_ne_bounds (A := cpqLeftSubgroup p q) hLb
    (P := (· = cpqRightSubgroup p q))
    (hAt := (zmodMul_subgroups hp hq hpq).2.2.2.1)
    (hPb := (zmodMul_subgroups hp hq hpq).2.2.1.symm)
    (hPA := (zmodMul_subgroups hp hq hpq).2.2.2.2.2.1)
    (hPt := fun h ↦ (zmodMul_subgroups hp hq hpq).2.2.2.2.1 h.symm)
    (hP_conj := fun _ {_} h ↦ by rwa [Subgroup.Normal.conjAct inferInstance])
    (hcases := (zmodMul_subgroups hp hq hpq).2.2.2.2.2.2)
  have h12 : cpqLeftBisatTS hp hq hpq ≠ cpqRightBisatTS hp hq hpq :=
    ne_of_rel_of_not_rel (Or.inr (Or.inl ⟨rfl, rfl⟩)) fun h ↦
      ((rel_top_semiprimeWingBisatTS (cpqLeftSubgroup p q)).mp h).elim hLt hLR
  have h02 : (⊥ : TransferSystem _) ≠ cpqRightBisatTS hp hq hpq :=
    (ne_of_rel_of_not_rel (T₂ := ⊥) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (zmodMul_subgroups hp hq hpq).2.2.2.2.1).symm
  have h23 : cpqRightBisatTS hp hq hpq ≠ ⊤ :=
    (ne_of_rel_of_not_rel (T₁ := ⊤) (le_top : cpqLeftSubgroup p q ≤ ⊤) fun h ↦
      ((rel_top_semiprimeWingBisatTS (cpqLeftSubgroup p q)).mp h).elim hLt hLR).symm
  exact card_subtype_eq_four h01 h02 h03 h12 h13 h23 (isBisaturated_zmodMul_iff hp hq hpq)

/-- Every Hasse path from `⊥` to `⊤` in `TransferSystem (Multiplicative (ZMod (p * q)))` for
distinct primes `p ≠ q` passes through at most `3` bisaturated transfer systems. -/
theorem hassePathBisaturatedCount_le_three_zmod_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {m : ℕ} {g : Fin (m + 1) → TransferSystem (Multiplicative (ZMod (p * q)))}
    (hg : IsHassePath (⊥ : TransferSystem (Multiplicative (ZMod (p * q)))) ⊤ g) :
    hassePathBisaturatedCount g ≤ 3 := by
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨_, _, _, hLt, hRt, hLR, _⟩ := zmodMul_subgroups hp hq hpq
  let TL := cpqLeftBisatTS hp hq hpq; let TR := cpqRightBisatTS hp hq hpq
  have hnLR : ¬ TL ≤ TR := fun h ↦
    ((rel_top_semiprimeWingBisatTS _).mp (h _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)))).elim hLt hLR
  have hnRL : ¬ TR ≤ TL := fun h ↦
    ((rel_top_semiprimeWingBisatTS _).mp (h _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)))).elim hRt hLR.symm
  have hincomp : ∀ i j : Fin (m + 1), ¬ (g i = TL ∧ g j = TR) := fun i j ⟨hi, hj⟩ ↦
    (le_total i j).elim (fun h ↦ hnLR (hi ▸ hj ▸ hg.strictMono.monotone h))
      fun h ↦ hnRL (hj ▸ hi ▸ hg.strictMono.monotone h)
  have hfinj : Function.Injective (fun x : {i : Fin (m + 1) // (g i).IsBisaturated} ↦ g x.1) :=
    fun _ _ h ↦ Subtype.ext (hg.injective h)
  by_cases hexR : ∃ j, g j = TR
  · obtain ⟨j, hj⟩ := hexR
    refine card_le_of_forall_mem_range ![⊥, TR, ⊤] _ hfinj fun ⟨i, hi⟩ ↦ ?_
    rcases (isBisaturated_zmodMul_iff hp hq hpq (g i)).mp hi with h | h | h | h
    exacts [⟨0, h⟩, (hincomp i j ⟨h, hj⟩).elim, ⟨1, h⟩, ⟨2, h⟩]
  · refine card_le_of_forall_mem_range ![⊥, TL, ⊤] _ hfinj fun ⟨i, hi⟩ ↦ ?_
    rcases (isBisaturated_zmodMul_iff hp hq hpq (g i)).mp hi with h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, (hexR ⟨i, h⟩).elim, ⟨2, h⟩]

/-- Both distinct length-`4` shortest Hasse paths from `⊥` to `⊤` in
`TransferSystem (Multiplicative (ZMod (p * q)))` pass through `3` of the `4` bisaturated transfer
systems, demonstrating that shortest Hasse paths need neither be unique nor pass through all
bisaturated transfer systems. -/
theorem exists_ne_shortestPaths_not_all_bisaturated_zmod_mul {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) :
    ∃ f₁ f₂ : Fin (4 + 1) → TransferSystem (Multiplicative (ZMod (p * q))),
      f₁ ≠ f₂ ∧ IsHassePath ⊥ ⊤ f₁ ∧ IsHassePath ⊥ ⊤ f₂ ∧
        hassePathBisaturatedCount f₁ = 3 ∧ hassePathBisaturatedCount f₂ = 3 := by
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨hG, hLb, hRb, hLt, hRt, hLR, hcases⟩ := zmodMul_subgroups hp hq hpq
  let P₁ := semiprimeDiamondPath hp hq hG (cpqLeftSubgroup p q) (cpqRightSubgroup p q)
    hLb hLt (· = cpqRightSubgroup p q) rfl hRb.symm hLR (fun h ↦ hRt h.symm)
    (fun _ {_} h ↦ by rwa [Subgroup.Normal.conjAct inferInstance])
    (fun hK hH ↦ ⟨1, by rw [map_one, one_smul, hK, hH]⟩) hcases
  let P₂ := semiprimeDiamondPath hp hq hG (cpqRightSubgroup p q) (cpqLeftSubgroup p q)
    hRb hRt (· = cpqLeftSubgroup p q) rfl hLb.symm hLR.symm (fun h ↦ hLt h.symm)
    (fun _ {_} h ↦ by rwa [Subgroup.Normal.conjAct inferInstance])
    (fun hK hH ↦ ⟨1, by rw [map_one, one_smul, hK, hH]⟩) fun H ↦ by
      rcases hcases H with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl),
        Or.inr (Or.inr (Or.inr rfl))]
  refine ⟨P₁.1, P₂.1, fun hEq ↦ ?_, P₁.2.1, P₂.2.1, P₁.2.2.1, P₂.2.2.1⟩
  have h1 : (P₁.1 1).rel ⊥ (cpqRightSubgroup p q) := by rw [P₁.2.2.2]; exact Or.inr ⟨rfl, rfl⟩
  have h2 : (P₂.1 1).rel ⊥ (cpqRightSubgroup p q) := congrFun hEq 1 ▸ h1
  rw [P₂.2.2.2] at h2
  exact h2.elim (fun h0 ↦ hRb h0.symm) fun ⟨_, hRL⟩ ↦ hLR hRL.symm

/-- `BisaturatedShortestPathConjecture` holds for `Multiplicative (ZMod (p * q))` for all distinct
primes `p ≠ q`. -/
theorem bisaturatedShortestPathConjecture_zmod_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    BisaturatedShortestPathConjecture (Multiplicative (ZMod (p * q))) := by
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨f₁, _, _, hf₁, _, _, _⟩ :=
    exists_ne_shortestPaths_not_all_bisaturated_zmod_mul hp hq hpq
  refine bisaturatedShortestPathConjecture_of_eq (shortestPathLength_zmod_mul hp hq hpq) hf₁
    fun f hf _ g hg ↦ ?_
  have hbis2 : (f 2).IsBisaturated := by
    rcases zmodMul_shortestPath_step_two hp hq hpq hf with hL | hR
    · exact (isBisaturated_zmodMul_iff hp hq hpq (f 2)).mpr
        (Or.inr (Or.inl (hL.trans semiprimeWingBisatTS_eq_generate.symm)))
    · exact (isBisaturated_zmodMul_iff hp hq hpq (f 2)).mpr
        (Or.inr (Or.inr (Or.inl (hR.trans semiprimeWingBisatTS_eq_generate.symm))))
  have h3_le : 3 ≤ hassePathBisaturatedCount f :=
    exists_ne_bot_ne_top_bisaturated_of_path hf (by decide : (2 : Fin 5) ≠ 0) (by decide) hbis2
  exact (hassePathBisaturatedCount_le_three_zmod_mul hp hq hpq hg).trans h3_le

/-! ### 5. Odd-Prime Dihedral Group $D_p$ (`3` Bisaturated Systems, Length-`4` Shortest Path) -/

private lemma dihedralPrime_subgroups {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (DihedralGroup p) = 2 * p ∧
      Nat.card (TauCeti.dihedralRotations p) = p ∧
      (∀ H : Subgroup (DihedralGroup p),
        H = ⊥ ∨ H = TauCeti.dihedralRotations p ∨ Nat.card H = 2 ∨ H = ⊤) ∧
      (∀ K H : Subgroup (DihedralGroup p), Nat.card K = 2 → Nat.card H = 2 →
        ∃ g : DihedralGroup p, ConjAct.toConjAct g • K = H) := by
  have hcG : Nat.card (DihedralGroup p) = 2 * p := DihedralGroup.nat_card
  have hcR : Nat.card (TauCeti.dihedralRotations p) = p := TauCeti.card_dihedralRotations p
  have hds (k : ZMod p) : DihedralGroup.dihedralSubgroup p 1 k =
      Subgroup.zpowers (DihedralGroup.sr k) := by
    rw [DihedralGroup.dihedralSubgroup_def, Nat.div_one, ZMod.natCast_self,
      DihedralGroup.r_zero, Subgroup.closure_insert_one, Subgroup.zpowers_eq_closure]
  have hsr_of_two : ∀ H : Subgroup (DihedralGroup p), Nat.card H = 2 →
      ∃ j : ZMod p, H = Subgroup.zpowers (DihedralGroup.sr j) := fun H hc2 ↦ by
    have hnR : ¬ H ≤ TauCeti.dihedralRotations p := fun hle ↦ by
      have hd := Subgroup.card_dvd_of_le hle; rw [hc2, hcR] at hd
      exact hp2 ((hp.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)).symm
    obtain ⟨hdvd, j, _, hH⟩ := DihedralGroup.subgroup_closure_r_sr hp.pos hnR
    rcases hp.eq_one_or_self_of_dvd _ hdvd with hd1 | hdp
    · exact ⟨j, by rw [hH, hd1, ← DihedralGroup.dihedralSubgroup_def, hds]⟩
    · have hp_le := Subgroup.card_le_of_le (inf_le_left : H ⊓ TauCeti.dihedralRotations p ≤ H)
      have := hp.two_le; rw [hdp, hc2] at hp_le; omega
  have hcases : ∀ H : Subgroup (DihedralGroup p),
      H = ⊥ ∨ H = TauCeti.dihedralRotations p ∨ Nat.card H = 2 ∨ H = ⊤ := fun H ↦ by
    obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp (hcG ▸ Subgroup.card_subgroup_dvd_card H)
    rcases Nat.prime_two.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
      rcases hp.eq_one_or_self_of_dvd b hb with rfl | hbp
    · exact Or.inl ((Subgroup.eq_bot_iff_card H).mpr (by simpa using hab.symm))
    · refine Or.inr (Or.inl (Subgroup.eq_of_le_of_card_ge (by_contra fun hnR ↦ ?_)
        (by rw [← hab, hbp, one_mul, hcR])))
      obtain ⟨_, _, hj, _⟩ := DihedralGroup.subgroup_closure_r_sr hp.pos hnR
      have hd := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hj)
      rw [Nat.card_zpowers, DihedralGroup.orderOf_sr, ← hab, hbp, one_mul] at hd
      exact hp2 ((hp.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)).symm
    · exact Or.inr (Or.inr (Or.inl (by simpa using hab.symm)))
    · exact Or.inr (Or.inr (Or.inr (Subgroup.eq_top_of_card_eq H (by rw [← hab, hbp, hcG]))))
  refine ⟨hcG, hcR, hcases, fun K H hK hH ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hsr_of_two K hK; obtain ⟨j, rfl⟩ := hsr_of_two H hH
  have horb := mem_orbit_dihedralSubgroup_of_odd hp.pos (one_dvd p)
    (by simpa using hp.odd_of_ne_two hp2) j i
  rw [hds, hds, MulAction.mem_orbit_iff] at horb; obtain ⟨g, hg⟩ := horb
  exact ⟨ConjAct.ofConjAct g, by simpa using hg⟩

private abbrev dpRotBisatTS {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    TransferSystem (DihedralGroup p) :=
  have := TauCeti.dihedralRotations_normal p; have := hp.two_le
  let d := dihedralPrime_subgroups hp hp2
  semiprimeWingBisatTS Nat.prime_two hp d.1 (TauCeti.dihedralRotations p)
    (fun h ↦ by have hc := d.2.1; rw [h, Subgroup.card_top, d.1] at hc; omega)
    (fun H ↦ Nat.card H = 2) (by rw [Subgroup.card_bot]; omega) (fun h ↦ hp2 (d.2.1.symm.trans h))
    (by rw [Subgroup.card_top, d.1]; omega)
    (fun g {H} h ↦
      (ConjClass.card_eq_of_mkConjClass_eq (ConjClass.mkConjClass_toConjAct_smul g H)).trans h)
    d.2.2.1

private lemma isBisaturated_dihedralPrime_iff {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    (T : TransferSystem (DihedralGroup p)) :
    T.IsBisaturated ↔ T = ⊥ ∨ T = dpRotBisatTS hp hp2 ∨ T = ⊤ := by
  have := TauCeti.dihedralRotations_normal p
  obtain ⟨hcG, hcR, hcases, hconj⟩ := dihedralPrime_subgroups hp hp2
  have hRb : TauCeti.dihedralRotations p ≠ ⊥ :=
    fun h ↦ hp.ne_one (by rw [← hcR, h, Subgroup.card_bot])
  refine ⟨fun hT ↦ ?_, fun h ↦ h.elim (· ▸ isBisaturated_bot)
    (·.elim (· ▸ isBisaturated_semiprimeWingBisatTS hRb) (· ▸ isBisaturated_top))⟩
  rcases eq_bot_or_eq_top_or_exists_generate_of_isBisaturated Nat.prime_two hp hcG hT with
    rfl | rfl | ⟨K, hKb, hKt, hKT, hbt, hEq⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · rcases hcases K with rfl | rfl | hc2 | rfl
    · exact (hKb rfl).elim
    · exact Or.inr (Or.inl (hEq.trans semiprimeWingBisatTS_eq_generate.symm))
    · obtain ⟨g, hg⟩ := hconj K (Subgroup.zpowers (DihedralGroup.sr 0)) hc2
        (by rw [Nat.card_zpowers, DihedralGroup.orderOf_sr])
      have hsr0 : T.rel (Subgroup.zpowers (DihedralGroup.sr 0)) ⊤ := by
        simpa [hg, Subgroup.Normal.conjAct inferInstance] using T.conj g hKT
      exact (hbt (T.trans (dihedralPrime_bot_zpowers_sr_of_rel_top hp hp2 hsr0) hsr0)).elim
    · exact (hKt rfl).elim

/-- For any odd prime `p`, `DihedralGroup p` has `3` bisaturated transfer systems (`⊥`,
`generate {(C_p, ⊤)}`, and `⊤`). -/
theorem card_isBisaturated_dihedralPrime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {T : TransferSystem (DihedralGroup p) // T.IsBisaturated} = 3 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have := TauCeti.dihedralRotations_normal p; have := hp.two_le
  obtain ⟨hcG, hcR, hcases, _⟩ := dihedralPrime_subgroups hp hp2
  have hRb : TauCeti.dihedralRotations p ≠ ⊥ :=
    fun h ↦ hp.ne_one (by rw [← hcR, h, Subgroup.card_bot])
  obtain ⟨h01, h02, h12⟩ := semiprimeWingBisatTS_ne_bounds (A := TauCeti.dihedralRotations p) hRb
    (hr := Nat.prime_two) (hs := hp) (hcard := hcG)
    (hAt := fun h ↦ by have hc := hcR; rw [h, Subgroup.card_top, hcG] at hc; omega)
    (P := fun H ↦ Nat.card H = 2) (hPb := by rw [Subgroup.card_bot]; omega)
    (hPA := fun h ↦ hp2 (hcR.symm.trans h)) (hPt := by rw [Subgroup.card_top, hcG]; omega)
    (hP_conj := fun g {H} h ↦
      (ConjClass.card_eq_of_mkConjClass_eq (ConjClass.mkConjClass_toConjAct_smul g H)).trans h)
    (hcases := hcases)
  exact card_subtype_eq_three h01 h02 h12 (isBisaturated_dihedralPrime_iff hp hp2)

/-- `BisaturatedShortestPathConjecture` holds for `DihedralGroup p` for every odd prime `p`. -/
theorem bisaturatedShortestPathConjecture_dihedralPrime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    BisaturatedShortestPathConjecture (DihedralGroup p) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have := TauCeti.dihedralRotations_normal p; have := hp.two_le
  obtain ⟨hcG, hcR, hcases, hconj⟩ := dihedralPrime_subgroups hp hp2
  have hRb : TauCeti.dihedralRotations p ≠ ⊥ :=
    fun h ↦ hp.ne_one (by rw [← hcR, h, Subgroup.card_bot])
  have hRt : TauCeti.dihedralRotations p ≠ ⊤ :=
    fun h ↦ (by have hc := hcR; rw [h, Subgroup.card_top, hcG] at hc; omega)
  let P := semiprimeDiamondPath Nat.prime_two hp hcG (TauCeti.dihedralRotations p)
    (Subgroup.zpowers (DihedralGroup.sr 0)) hRb hRt (fun H ↦ Nat.card H = 2)
    (by rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]) (by rw [Subgroup.card_bot]; omega)
    (fun h ↦ hp2 (hcR.symm.trans h)) (by rw [Subgroup.card_top, hcG]; omega)
    (fun g {H} h ↦
      (ConjClass.card_eq_of_mkConjClass_eq (ConjClass.mkConjClass_toConjAct_smul g H)).trans h)
    (fun hK hH ↦ hconj _ _ hK hH) hcases
  refine bisaturatedShortestPathConjecture_of_eq (shortestPathLength_dihedralPrime hp hp2) P.2.1
    fun f hf _ g hg ↦ ?_
  have h2_eq : f 2 = dpRotBisatTS hp hp2 :=
    (dihedralPrime_shortestPath_step_two hp hp2 hf).trans semiprimeWingBisatTS_eq_generate.symm
  have h3_le : 3 ≤ hassePathBisaturatedCount f :=
    exists_ne_bot_ne_top_bisaturated_of_path hf (by decide : (2 : Fin 5) ≠ 0) (by decide)
      (h2_eq ▸ (isBisaturated_dihedralPrime_iff hp hp2 _).mpr (Or.inr (Or.inl rfl)))
  exact (hassePathBisaturatedCount_le_card hg).trans
    ((card_isBisaturated_dihedralPrime hp hp2).trans_le h3_le)

/-! ### 6. Counterexample to `BisaturatedShortestPathConjecture` on $A_4$ -/

private lemma card_a4_eq_twelve : Nat.card (alternatingGroup (Fin 4)) = 12 :=
  card_of_card_eq_four (by simp)

private lemma card_kleinFour_a4 : Nat.card (kleinFour (Fin 4)) = 4 :=
  kleinFour_card_of_card_eq_four (by simp)

private lemma a4_not_bot_top_of_not_v4_top {T : TransferSystem (alternatingGroup (Fin 4))}
    (hbt : ¬ T.rel ⊥ ⊤) :
    ∀ X : Subgroup (alternatingGroup (Fin 4)), T.rel X ⊤ →
      X = ⊤ ∨ X = kleinFour (Fin 4) := fun X hXT ↦ by
  rcases conjClass_a4_eq_cases (mkConjClass X) with hcX | hcX | hcX | hcX | hcX
  · have hXb : X = ⊥ := (Subgroup.eq_bot_iff_card X).mpr
      ((ConjClass.card_eq_of_mkConjClass_eq hcX).trans Subgroup.card_bot)
    exact (hbt (hXb ▸ hXT)).elim
  · obtain ⟨g, hg⟩ := ConjClass.mkConjClass_eq_iff.mp hcX
    have hx2T : T.rel a4TwoSubgroup ⊤ := by
      simpa [hg, Subgroup.Normal.conjAct inferInstance] using T.conj g hXT
    let g₃ : alternatingGroup (Fin 4) := ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 2,
      (Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide : (0 : Fin 4) ≠ 1)
        (by decide : (0 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 2)).mem_alternatingGroup⟩
    have hx2' : T.rel (ConjAct.toConjAct g₃ • a4TwoSubgroup) ⊤ := by
      simpa [Subgroup.Normal.conjAct inferInstance] using T.conj g₃ hx2T
    have hc2 : Nat.card a4TwoSubgroup = 2 := by
      rw [a4TwoSubgroup_def, Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
    let M := (ConjAct.toConjAct g₃ • a4TwoSubgroup) ⊓ a4TwoSubgroup
    have hd : Nat.card M ∣ 2 := by
      have h0 := Subgroup.card_dvd_of_le (inf_le_right : M ≤ _); rwa [hc2] at h0
    have hinf : M = ⊥ := by
      rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with h1 | h2
      · exact (Subgroup.eq_bot_iff_card M).mpr h1
      · have heqR : M = a4TwoSubgroup :=
          Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h2, hc2])
        have heqL : M = ConjAct.toConjAct g₃ • a4TwoSubgroup :=
          Subgroup.eq_of_le_of_card_ge inf_le_left
            (by rw [h2, ConjClass.card_eq_of_mkConjClass_eq
              (ConjClass.mkConjClass_toConjAct_smul g₃ a4TwoSubgroup), hc2])
        let x₂ : alternatingGroup (Fin 4) := ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3,
          Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
            (Equiv.Perm.swap_isSwap_iff.mpr (by decide))
            (Equiv.Perm.swap_isSwap_iff.mpr (by decide))⟩
        have hmem : g₃ * x₂ * g₃⁻¹ ∈ a4TwoSubgroup := by
          rw [← heqR, heqL, Subgroup.mem_smul_pointwise_iff_exists]
          exact ⟨x₂, a4TwoSubgroup_def ▸ Subgroup.mem_zpowers x₂, rfl⟩
        rw [a4TwoSubgroup_def] at hmem
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
        have hx2_ord : orderOf x₂ = 2 := orderOf_eq_prime (by decide) (by decide)
        rw [← zpow_mod_orderOf, hx2_ord] at hk
        rcases Int.emod_two_eq_zero_or_one k with hm | hm
        · have hk' : x₂ ^ (0 : ℤ) = g₃ * x₂ * g₃⁻¹ := by simpa [hm] using hk
          exact absurd hk' (by decide)
        · have hk' : x₂ ^ (1 : ℤ) = g₃ * x₂ * g₃⁻¹ := by simpa [hm] using hk
          exact absurd hk' (by decide)
    exact (hbt (T.trans (by simpa [M, hinf] using T.restrict hx2' (le_top : a4TwoSubgroup ≤ ⊤))
      hx2T)).elim
  · have hnormV : (kleinFour (Fin 4)).Normal := normal_kleinFour (by simp)
    obtain ⟨g, hg⟩ := ConjClass.mkConjClass_eq_iff.mp hcX.symm
    rw [hnormV.conjAct] at hg; exact Or.inr hg.symm
  · obtain ⟨g, hg⟩ := ConjClass.mkConjClass_eq_iff.mp hcX
    have hc3T : T.rel a4ThreeSubgroup ⊤ := by
      simpa [hg, Subgroup.Normal.conjAct inferInstance] using T.conj g hXT
    let x₂ : alternatingGroup (Fin 4) := ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3,
      Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
        (Equiv.Perm.swap_isSwap_iff.mpr (by decide))
        (Equiv.Perm.swap_isSwap_iff.mpr (by decide))⟩
    have hc3' : T.rel (ConjAct.toConjAct x₂ • a4ThreeSubgroup) ⊤ := by
      simpa [Subgroup.Normal.conjAct inferInstance] using T.conj x₂ hc3T
    have hc3_card : Nat.card a4ThreeSubgroup = 3 := by
      rw [a4ThreeSubgroup_def, Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)
    let M := (ConjAct.toConjAct x₂ • a4ThreeSubgroup) ⊓ a4ThreeSubgroup
    have hd : Nat.card M ∣ 3 := by
      have h0 := Subgroup.card_dvd_of_le (inf_le_right : M ≤ _); rwa [hc3_card] at h0
    have hinf : M = ⊥ := by
      rcases Nat.prime_three.eq_one_or_self_of_dvd _ hd with h1 | h3
      · exact (Subgroup.eq_bot_iff_card M).mpr h1
      · have heqR : M = a4ThreeSubgroup :=
          Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [h3, hc3_card])
        have heqL : M = ConjAct.toConjAct x₂ • a4ThreeSubgroup :=
          Subgroup.eq_of_le_of_card_ge inf_le_left
            (by rw [h3, ConjClass.card_eq_of_mkConjClass_eq
              (ConjClass.mkConjClass_toConjAct_smul x₂ a4ThreeSubgroup), hc3_card])
        let g₃ : alternatingGroup (Fin 4) := ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 2,
          (Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide : (0 : Fin 4) ≠ 1)
            (by decide : (0 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 2)).mem_alternatingGroup⟩
        have hmem : x₂ * g₃ * x₂⁻¹ ∈ a4ThreeSubgroup := by
          rw [← heqR, heqL, Subgroup.mem_smul_pointwise_iff_exists]
          exact ⟨g₃, a4ThreeSubgroup_def ▸ Subgroup.mem_zpowers g₃, rfl⟩
        rw [a4ThreeSubgroup_def] at hmem
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
        have hg3_ord : orderOf g₃ = 3 := orderOf_eq_prime (by decide) (by decide)
        rw [← zpow_mod_orderOf, hg3_ord] at hk
        have hmod := Int.emod_nonneg k (by decide : (3 : ℤ) ≠ 0)
        have hlt := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 3)
        interval_cases hm : k % 3
        · exact absurd hk (by decide)
        · exact absurd hk (by decide)
        · exact absurd hk (by decide)
    exact (hbt (T.trans (by simpa [M, hinf] using T.restrict hc3' (le_top : a4ThreeSubgroup ≤ ⊤))
      hc3T)).elim
  · exact Or.inl (Subgroup.eq_top_of_card_eq X
      ((ConjClass.card_eq_of_mkConjClass_eq hcX).trans Subgroup.card_top))

private def a4KleinBisatTS : TransferSystem (alternatingGroup (Fin 4)) where
  rel K H := K = H ∨ (K = kleinFour (Fin 4) ∧ H = ⊤) ∨ (K = ⊥ ∧ Nat.card H = 3)
  le_of_rel := by rintro K H (rfl | ⟨rfl, rfl⟩ | ⟨rfl, _⟩) <;> simp
  refl _ := Or.inl rfl
  trans := by
    rintro L K H (rfl | ⟨rfl, rfl⟩ | ⟨rfl, hcK⟩) (rfl | ⟨hK, rfl⟩ | ⟨hK, hcH⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hK, rfl⟩)
    · exact Or.inr (Or.inr ⟨hK, hcH⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · have hc := card_kleinFour_a4
      rw [← hK, Subgroup.card_top, card_a4_eq_twelve] at hc; omega
    · have h1 := Subgroup.card_top (G := alternatingGroup (Fin 4))
      rw [hK, Subgroup.card_bot, card_a4_eq_twelve] at h1; omega
    · exact Or.inr (Or.inr ⟨rfl, hcK⟩)
    · have hc := card_kleinFour_a4; rw [← hK, hcK] at hc; omega
    · rw [hK, Subgroup.card_bot] at hcK; omega
  restrict := by
    rintro K H L (rfl | ⟨rfl, rfl⟩ | ⟨rfl, hcH⟩) hLH
    · exact Or.inl (inf_of_le_right hLH)
    · rcases conjClass_a4_eq_cases (mkConjClass L) with hcL | hcL | hcL | hcL | hcL
      · have hLb : L = ⊥ := (Subgroup.eq_bot_iff_card L).mpr
          ((ConjClass.card_eq_of_mkConjClass_eq hcL).trans Subgroup.card_bot)
        exact Or.inl (by simp [hLb])
      · have hL_le_V : L ≤ kleinFour (Fin 4) := by
          obtain ⟨g, hg⟩ := ConjClass.mkConjClass_eq_iff.mp hcL.symm
          have hnormV : (kleinFour (Fin 4)).Normal := normal_kleinFour (by simp)
          have h2_le_V : a4TwoSubgroup ≤ kleinFour (Fin 4) := by
            rw [a4TwoSubgroup_def, Subgroup.zpowers_le, kleinFour]
            exact Subgroup.subset_closure
              (Equiv.Perm.cycleType_swap_mul_swap_of_nodup
                (by decide : [(0 : Fin 4), 1, 2, 3].Nodup))
          rw [← hg]
          exact hnormV.conjAct g ▸ Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr h2_le_V
        exact Or.inl (inf_of_le_right hL_le_V)
      · have hnormV : (kleinFour (Fin 4)).Normal := normal_kleinFour (by simp)
        obtain ⟨g, hg⟩ := ConjClass.mkConjClass_eq_iff.mp hcL.symm
        rw [hnormV.conjAct] at hg; rw [← hg, inf_idem]; exact Or.inl rfl
      · have hc3 : Nat.card L = 3 := (ConjClass.card_eq_of_mkConjClass_eq hcL).trans
          (by rw [a4ThreeSubgroup_def, Nat.card_zpowers]
              exact orderOf_eq_prime (by decide) (by decide))
        let M := kleinFour (Fin 4) ⊓ L
        have hd1 : Nat.card M ∣ 4 := by
          have hd := Subgroup.card_dvd_of_le (inf_le_left : M ≤ _)
          rwa [card_kleinFour_a4] at hd
        have hd2 : Nat.card M ∣ 3 := by
          have hd := Subgroup.card_dvd_of_le (inf_le_right : M ≤ _); rwa [hc3] at hd
        have hinf : M = ⊥ :=
          (Subgroup.eq_bot_iff_card M).mpr (Nat.eq_one_of_dvd_coprimes (by decide) hd1 hd2)
        exact Or.inr (Or.inr ⟨hinf, hc3⟩)
      · have hLt : L = ⊤ := Subgroup.eq_top_of_card_eq L
          ((ConjClass.card_eq_of_mkConjClass_eq hcL).trans Subgroup.card_top)
        rw [hLt, inf_top_eq]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · have hd : Nat.card L ∣ 3 := hcH ▸ Subgroup.card_dvd_of_le hLH
      rcases Nat.prime_three.eq_one_or_self_of_dvd _ hd with h1 | h3
      · exact Or.inl (by simp [(Subgroup.eq_bot_iff_card L).mpr h1])
      · exact Or.inr (Or.inr ⟨bot_inf_eq L, h3⟩)
  conj {K H} g h := by
    have hnormV : (kleinFour (Fin 4)).Normal := normal_kleinFour (by simp)
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, hcH⟩
    · exact Or.inl rfl
    · rw [hnormV.conjAct (ConjAct.toConjAct g), Subgroup.Normal.conjAct inferInstance]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨Subgroup.smul_bot _,
        (ConjClass.card_eq_of_mkConjClass_eq (ConjClass.mkConjClass_toConjAct_smul g H)).trans hcH⟩)

private lemma a4KleinBisatTS_eq_generate :
    a4KleinBisatTS =
      TransferSystem.generate {(kleinFour (Fin 4), (⊤ : Subgroup (alternatingGroup (Fin 4))))} := by
  refine le_antisymm (fun K H hrel ↦ ?_)
    (TransferSystem.generate_le_iff.mpr fun _ hp _ ↦
      (Set.mem_singleton_iff.mp hp) ▸ Or.inr (Or.inl ⟨rfl, rfl⟩))
  let G0 :=
    TransferSystem.generate {(kleinFour (Fin 4), (⊤ : Subgroup (alternatingGroup (Fin 4))))}
  have hV_top : G0.rel (kleinFour (Fin 4)) ⊤ :=
    TransferSystem.rel_generate_of_mem (Set.mem_singleton _) le_top
  rcases hrel with rfl | ⟨rfl, rfl⟩ | ⟨rfl, hcH⟩
  · exact G0.refl K
  · exact hV_top
  · let M := kleinFour (Fin 4) ⊓ H
    have hd1 : Nat.card M ∣ 4 := by
      have hd := Subgroup.card_dvd_of_le (inf_le_left : M ≤ _)
      rwa [card_kleinFour_a4] at hd
    have hd2 : Nat.card M ∣ 3 := by
      have hd := Subgroup.card_dvd_of_le (inf_le_right : M ≤ _); rwa [hcH] at hd
    have hinf : M = ⊥ :=
      (Subgroup.eq_bot_iff_card M).mpr (Nat.eq_one_of_dvd_coprimes (by decide) hd1 hd2)
    simpa only [M, hinf] using G0.restrict hV_top (le_top : H ≤ ⊤)

private lemma isBisaturated_generate_kleinFour_top :
    (TransferSystem.generate
      {(kleinFour (Fin 4), (⊤ : Subgroup (alternatingGroup (Fin 4))))}).IsBisaturated := by
  refine ⟨?_, isCosaturated_generate_of_snd_eq_top fun _ hp ↦
    congrArg Prod.snd (Set.mem_singleton_iff.mp hp)⟩
  rw [← a4KleinBisatTS_eq_generate]
  intro L K H hLK hKH hLH
  rcases hLK.eq_or_lt with rfl | hLK_lt; · exact hLH
  rcases hKH.eq_or_lt with rfl | hKH_lt; · exact a4KleinBisatTS.refl K
  exfalso
  rcases hLH with rfl | ⟨rfl, rfl⟩ | ⟨rfl, hcH⟩
  · exact (hLK_lt.trans hKH_lt).ne rfl
  · have h4_lt : 4 < Nat.card K := by
      have h := Subgroup.card_lt_of_lt hLK_lt; rwa [card_kleinFour_a4] at h
    have hlt_12 : Nat.card K < 12 := by
      have h := Subgroup.card_lt_of_lt hKH_lt; rwa [Subgroup.card_top, card_a4_eq_twelve] at h
    have hd4 : 4 ∣ Nat.card K := by
      have h := Subgroup.card_dvd_of_le hLK_lt.le; rwa [card_kleinFour_a4] at h
    obtain ⟨k, hk⟩ := hd4
    have hd12 : Nat.card K ∣ 12 := card_a4_eq_twelve ▸ Subgroup.card_subgroup_dvd_card K
    have hk_le : k ≤ 3 := Nat.le_of_dvd (by decide)
      ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp (by simpa [hk] using hd12))
    rw [hk] at h4_lt hlt_12 hd12
    interval_cases k
    · omega
    · omega
    · exact absurd hd12 (by decide)
    · omega
  · have h1_lt : 1 < Nat.card K :=
      Subgroup.card_bot (G := alternatingGroup (Fin 4)) ▸ Subgroup.card_lt_of_lt hLK_lt
    have hlt_3 : Nat.card K < 3 := hcH ▸ Subgroup.card_lt_of_lt hKH_lt
    have hd3 : Nat.card K ∣ 3 := hcH ▸ Subgroup.card_dvd_of_le hKH_lt.le
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ hd3 with _ | _ <;> omega

private lemma isBisaturated_a4_iff (T : TransferSystem (alternatingGroup (Fin 4))) :
    T.IsBisaturated ↔ T = ⊥ ∨
      T = TransferSystem.generate
        {(kleinFour (Fin 4), (⊤ : Subgroup (alternatingGroup (Fin 4))))} ∨ T = ⊤ := by
  refine ⟨fun hT ↦ ?_, fun h ↦ h.elim (· ▸ isBisaturated_bot)
    (·.elim (· ▸ isBisaturated_generate_kleinFour_top) (· ▸ isBisaturated_top))⟩
  by_cases hbt : T.rel ⊥ ⊤
  · exact Or.inr (Or.inr (TransferSystem.eq_top_iff_forall_rel_top.mpr
      fun K ↦ hT.1 bot_le le_top hbt))
  by_cases hVT : T.rel (kleinFour (Fin 4)) ⊤
  · have hEq := eq_generate_of_isCosaturated hT.2 (A := {kleinFour (Fin 4)}) fun X ↦ by
      simp only [Set.mem_singleton_iff]
      exact ⟨a4_not_bot_top_of_not_v4_top hbt X, fun h ↦ h.elim (· ▸ T.refl ⊤) (· ▸ hVT)⟩
    rw [Set.image_singleton] at hEq
    exact Or.inr (Or.inl hEq)
  · exact Or.inl (by_contra fun hne ↦ not_isCosaturated_of_ne_bot_of_rel_top_eq hne
      (fun X hXT ↦ (a4_not_bot_top_of_not_v4_top hbt X hXT).resolve_right
        fun hX ↦ hVT (hX ▸ hXT)) hT.2)

/-- `ExistsBisaturatedMaximizingShortestPath` holds on `alternatingGroup (Fin 4)` (witnessed by a
length-`6` shortest Hasse path visiting all `3` bisaturated transfer systems). -/
theorem existsBisaturatedMaximizingShortestPath_a4 :
    ExistsBisaturatedMaximizingShortestPath (alternatingGroup (Fin 4)) := by
  obtain ⟨f₁, _, hf₁, _, hf1_eq, _, _⟩ := exists_a4_shortestPaths_bisaturated_split
  have h3_le : 3 ≤ hassePathBisaturatedCount f₁ :=
    exists_ne_bot_ne_top_bisaturated_of_path hf₁ (by decide : (2 : Fin 7) ≠ 0) (by decide)
      (hf1_eq ▸ isBisaturated_generate_kleinFour_top)
  have hle_3 : ∀ {m : ℕ} (g : Fin (m + 1) → TransferSystem (alternatingGroup (Fin 4))),
      IsHassePath (⊥ : TransferSystem (alternatingGroup (Fin 4))) ⊤ g →
        hassePathBisaturatedCount g ≤ 3 := fun g hg ↦ by
    refine card_le_of_forall_mem_range
      ![⊥, TransferSystem.generate {(kleinFour (Fin 4), ⊤)}, ⊤]
      (fun x : {i // (g i).IsBisaturated} ↦ g x.1)
      (fun _ _ h ↦ Subtype.ext (hg.injective h)) fun ⟨i, hi⟩ ↦ ?_
    rcases (isBisaturated_a4_iff (g i)).mp hi with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  rw [existsBisaturatedMaximizingShortestPath_iff, shortestPathLength_a4]
  exact ⟨f₁, hf₁, fun _ g hg ↦ (hle_3 g hg).trans h3_le⟩

/-- `BisaturatedShortestPathConjecture` fails on `alternatingGroup (Fin 4)`: `shortestPathLength`
is `6` and one length-`6` shortest Hasse path visits `3` bisaturated transfer systems, whereas
another length-`6` shortest Hasse path visits only `2` (`⊥` and `⊤`). -/
theorem not_bisaturatedShortestPathConjecture_a4 :
    ¬ BisaturatedShortestPathConjecture (alternatingGroup (Fin 4)) := by
  intro hconj
  obtain ⟨f₁, f₂, hf₁, hf₂, hf1_eq, hf1_nrel, hf2_int⟩ :=
    exists_a4_shortestPaths_bisaturated_split
  have h3_le : 3 ≤ hassePathBisaturatedCount f₁ :=
    exists_ne_bot_ne_top_bisaturated_of_path hf₁ (by decide : (2 : Fin 7) ≠ 0) (by decide)
      (hf1_eq ▸ isBisaturated_generate_kleinFour_top)
  have hf2_le_2 : hassePathBisaturatedCount f₂ ≤ 2 := by
    refine card_le_of_forall_mem_range ![0, 6] Subtype.val Subtype.val_injective fun ⟨i, hi⟩ ↦ ?_
    by_cases hi0 : i = 0; · exact ⟨0, hi0⟩
    by_cases hi6 : i = 6; · exact ⟨1, hi6⟩
    exfalso
    rcases hf2_int i hi0 hi6 with ⟨hbt, hn3⟩ | htop_eq | ⟨hb2, htop_V⟩
    · exact hn3 (hi.1 bot_le le_top hbt)
    · exact not_isCosaturated_of_ne_bot_of_rel_top_eq
        (fun hbot ↦ hi0 (hf₂.injective (hbot.trans hf₂.1.symm))) htop_eq hi.2
    · have hle_gen : f₂ i ≤
          TransferSystem.generate
            {(kleinFour (Fin 4), (⊤ : Subgroup (alternatingGroup (Fin 4))))} := by
        rw [(TransferSystem.isCosaturated_iff_eq_generate_top (f₂ i)).mp hi.2]
        refine TransferSystem.generate_le_iff.mpr fun p hp _ ↦ ?_
        rcases htop_V p.1 (hp.1 ▸ hp.2) with hp1 | hpV
        · rw [hp1, hp.1]; exact (TransferSystem.generate _).refl ⊤
        · rw [← Prod.eta p, hpV, hp.1]
          exact TransferSystem.rel_generate_of_mem (Set.mem_singleton _) le_top
      exact hf1_nrel (hf1_eq.symm ▸ hle_gen _ _ hb2)
  have hconj' := hconj.2
  rw [shortestPathLength_a4] at hconj'
  have h3_le_2 := h3_le.trans ((hconj' f₂ hf₂ 6 f₁ hf₁).trans hf2_le_2)
  omega

end Papers.arxiv_2511_13439
