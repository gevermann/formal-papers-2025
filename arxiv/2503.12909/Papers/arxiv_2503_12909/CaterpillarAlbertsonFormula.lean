module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Topological
   Indices With Degree Sequence $\mathscr{D}$ of Tree", arXiv:2503.12909,
   https://arxiv.org/abs/2503.12909. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12909.Basic

/-!
# Caterpillar Albertson Irregularity Formula and Monotone Spine Minimization

This module formalizes under standard Lean axioms the exact Albertson irregularity formula for
caterpillar trees and the universal minimization of Albertson irregularity by monotone and antitone
spine-degree orderings from Hamoud and Abdullah (`arXiv:2503.12909`).

## Main declarations

- **Exact caterpillar Albertson formula**: `IsValidSpineDeg.two_le`,
  `albertsonIrregularity_caterpillarGraph`, `albertsonIrregularity_caterpillarOfSpineDeg`,
  `albertsonIrregularity_caterpillarOfSpineDeg_eq_sum_sub`.
- **Monotone and antitone spine minimization**:
  `albertsonIrregularity_caterpillarOfSpineDeg_of_monotone`,
  `albertsonIrregularity_caterpillarOfSpineDeg_of_monotone_endpoints`,
  `albertsonIrregularity_caterpillarOfSpineDeg_of_antitone`,
  `albertsonIrregularity_caterpillarOfSpineDeg_of_antitone_endpoints`,
  `albertsonIrregularity_caterpillarOfSpineDeg_le_comp_perm_of_monotone`,
  `albertsonIrregularity_caterpillarOfSpineDeg_le_comp_perm_of_antitone`.

## Source correspondence

Corresponds to `main.tex`:
- Proposition 2.4 (`\label{caterpillar}`, `main.tex` L134–137):
  `albertsonIrregularity_caterpillarGraph` –
  `albertsonIrregularity_caterpillarOfSpineDeg_eq_sum_sub`.
- Hypothesize 1 (`\label{hy.2}`, `main.tex` L199–237):
  `albertsonIrregularity_caterpillarOfSpineDeg_of_monotone` –
  `albertsonIrregularity_caterpillarOfSpineDeg_le_comp_perm_of_antitone`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2503_12909

/-! ### 1. Exact Caterpillar Albertson Formula -/

section CaterpillarFormula

private lemma two_mul_edgeDegreeSum_eq_sum_neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    2 * G.edgeDegreeSum w hw =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, w (G.degree u) (G.degree v) := by
  classical
  have h1 : ∑ d : G.Dart, w (G.degree d.fst) (G.degree d.snd) =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, w (G.degree u) (G.degree v) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_bij (fun d _ ↦ d.snd)
      (fun d hd ↦ (G.mem_neighborFinset u d.snd).mpr ((Finset.mem_filter.mp hd).2 ▸ d.adj))
      (fun d₁ hd₁ d₂ hd₂ hsnd ↦ by
        have hf₁ := (Finset.mem_filter.mp hd₁).2; have hf₂ := (Finset.mem_filter.mp hd₂).2
        rcases d₁ with ⟨⟨_, _⟩, _⟩; rcases d₂ with ⟨⟨_, _⟩, _⟩
        dsimp at hf₁ hf₂ hsnd; subst hf₁ hf₂ hsnd; rfl)
      (fun v hv ↦ ⟨⟨(u, v), (G.mem_neighborFinset u v).mp hv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
  have h2 : ∑ d : G.Dart, w (G.degree d.fst) (G.degree d.snd) = 2 * G.edgeDegreeSum w hw := by
    rw [SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def, Finset.mul_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge)
        (t := G.edgeFinset) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hfib : (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) =
          {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
        ext ⟨⟨a, b⟩, hab⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun h ↦ (Sym2.eq_iff.mp h).elim (fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact Or.inl rfl)
            (fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact Or.inr rfl),
          fun h ↦ h.elim (fun h1 ↦ by cases h1; rfl) (fun h2 ↦ by cases h2; exact Sym2.eq_swap)⟩
      have hne : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h ↦
        G.ne_of_adj huv (congrArg (fun d : G.Dart ↦ d.fst) h)
      rw [hfib, Finset.sum_pair hne]; dsimp; rw [hw (G.degree v) (G.degree u), two_mul]
  exact h2.symm.trans h1

private lemma sum_pathGraph_adj {r : ℕ} (hr : 1 ≤ r) (f : Fin r → Fin r → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    ∑ i : Fin r, ∑ j ∈ (SimpleGraph.pathGraph r).neighborFinset i, f i j =
      2 * ∑ i : Fin (r - 1), f ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
  have hstep : ∀ i : Fin r,
      ∑ j ∈ (SimpleGraph.pathGraph r).neighborFinset i, f i j =
        (∑ j : Fin r, if i.val + 1 = j.val then f i j else 0) +
          (∑ j : Fin r, if j.val + 1 = i.val then f i j else 0) := fun i ↦ by
    have hfilt : (SimpleGraph.pathGraph r).neighborFinset i =
        Finset.univ.filter (fun j : Fin r ↦ (SimpleGraph.pathGraph r).Adj i j) := by
      ext j; simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : (SimpleGraph.pathGraph r).Adj i j
    · rcases SimpleGraph.pathGraph_adj.mp hadj with h1 | h2
      · simp [hadj, h1, show ¬ j.val + 1 = i.val by omega]
      · simp [hadj, h2, show ¬ i.val + 1 = j.val by omega]
    · have hadj' : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
        simpa [SimpleGraph.pathGraph_adj] using hadj
      simp [hadj, show ¬ i.val + 1 = j.val by omega, show ¬ j.val + 1 = i.val by omega]
  have hforward : ∀ (g : Fin r → Fin r → ℝ),
      ∑ i : Fin r, ∑ j : Fin r, (if i.val + 1 = j.val then g i j else 0) =
        ∑ i : Fin (r - 1), g ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := fun g ↦ by
    have hinner : ∀ i : Fin r,
        (∑ j : Fin r, if i.val + 1 = j.val then g i j else 0) =
          if h : i.val + 1 < r then g i ⟨i.val + 1, h⟩ else 0 := fun i ↦ by
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
        · simp
        · intro b _ hne; simp [show i.val + 1 ≠ b.val from fun heq ↦ hne (Fin.ext heq.symm)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · exact Finset.sum_eq_zero fun j _ ↦ by simp [show i.val + 1 ≠ j.val by omega]
    simp_rw [hinner]
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [Fin.sum_univ_castSucc, show (if h : (Fin.last r').val + 1 < r' + 1 then
      g (Fin.last r') ⟨(Fin.last r').val + 1, h⟩ else 0) = 0 by simp, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (Fin.castSucc i).val + 1 < r' + 1 := by simp [i.isLt]
    split_ifs with h <;> [rfl; exact absurd hi h]
  have hback : ∑ i : Fin r, ∑ j : Fin r, (if j.val + 1 = i.val then f i j else 0) =
      ∑ i : Fin (r - 1), f ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
    rw [Finset.sum_comm]
    have hswap : (∑ j : Fin r, ∑ i : Fin r, if j.val + 1 = i.val then f i j else 0) =
        ∑ j : Fin r, ∑ i : Fin r, if j.val + 1 = i.val then f j i else 0 :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        split_ifs <;> [exact hf i j; rfl]
    rw [hswap, hforward f]
  simp_rw [hstep, Finset.sum_add_distrib]; rw [hforward f, hback, two_mul]

private lemma sum_fin_split_endpoints {r : ℕ} (hr : 2 ≤ r) (g : Fin r → ℝ) :
    ∑ i : Fin r, g i =
      g ⟨0, by omega⟩ + g ⟨r - 1, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r), g i := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨r - 1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hfilt : (Finset.univ.erase i₀).erase i₁ =
      Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r) := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and, ne_eq]
    refine ⟨fun ⟨h1, h0⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
    · have h1' : i.val ≠ r - 1 := fun heq ↦ h1 (Fin.ext heq)
      have h0' : i.val ≠ 0 := fun heq ↦ h0 (Fin.ext heq)
      have := i.isLt; omega
    · exact ⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp [i₁] at this; omega,
        fun heq ↦ by have := congrArg Fin.val heq; dsimp [i₀] at this; omega⟩
  have hmem1 : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀),
    ← Finset.add_sum_erase (Finset.univ.erase i₀) g hmem1, hfilt]; ring

/-- Exact Albertson irregularity formula for any parameterized caterpillar
`SimpleGraph.caterpillarGraph p` with `2 ≤ r` spine vertices. -/
theorem albertsonIrregularity_caterpillarGraph {r : ℕ} (hr : 2 ≤ r) (p : Fin r → ℕ) :
    (SimpleGraph.caterpillarGraph p).albertsonIrregularity =
      (((SimpleGraph.caterpillarGraph p).degree (.inl ⟨r - 1, by omega⟩) : ℝ) - 1) ^ 2 +
        (((SimpleGraph.caterpillarGraph p).degree (.inl ⟨0, by omega⟩) : ℝ) - 1) ^ 2 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r),
          (((SimpleGraph.caterpillarGraph p).degree (.inl i) : ℝ) - 1) *
            (((SimpleGraph.caterpillarGraph p).degree (.inl i) : ℝ) - 2)) +
        ∑ i : Fin (r - 1),
          |((SimpleGraph.caterpillarGraph p).degree (.inl ⟨i.val, by omega⟩) : ℝ) -
            ((SimpleGraph.caterpillarGraph p).degree (.inl ⟨i.val + 1, by omega⟩) : ℝ)| := by
  classical
  let G := SimpleGraph.caterpillarGraph p
  let d : Fin r → ℕ := fun i ↦ G.degree (.inl i)
  have hd_ge1 : ∀ i : Fin r, 1 ≤ d i := fun i ↦ by
    by_cases hend : i.val = 0 ∨ i.val + 1 = r
    · simp only [d, G, SimpleGraph.degree_caterpillarGraph_inl_of_endpoint p hr hend]; omega
    · have hi0 : 0 < i.val := by omega
      have hir : i.val + 1 < r := by have := i.isLt; omega
      simp only [d, G, SimpleGraph.degree_caterpillarGraph_inl_of_interior p hi0 hir]; omega
  have hdouble : 2 * G.albertsonIrregularity =
      ∑ u : Fin r ⊕ (Σ i : Fin r, Fin (p i)),
        ∑ v ∈ G.neighborFinset u, |(G.degree u : ℝ) - (G.degree v : ℝ)| := by
    rw [SimpleGraph.albertsonIrregularity_def, two_mul_edgeDegreeSum_eq_sum_neighborFinset]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma] at hdouble
  have hinr : ∑ i : Fin r, ∑ k : Fin (p i),
        ∑ v ∈ G.neighborFinset (.inr ⟨i, k⟩),
          |(G.degree (.inr ⟨i, k⟩) : ℝ) - (G.degree v : ℝ)| =
      ∑ i : Fin r, (p i : ℝ) * ((d i : ℝ) - 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconst : ∀ k : Fin (p i),
        (∑ v ∈ G.neighborFinset (.inr ⟨i, k⟩),
          |(G.degree (.inr ⟨i, k⟩) : ℝ) - (G.degree v : ℝ)|) = (d i : ℝ) - 1 := fun k ↦ by
      have hnb : G.neighborFinset (.inr ⟨i, k⟩) = {.inl i} := by
        ext (j | ⟨j, l⟩) <;> simp [G, eq_comm]
      rw [hnb, Finset.sum_singleton, SimpleGraph.degree_caterpillarGraph_inr, Nat.cast_one]
      have hd1 : (1 : ℝ) ≤ (d i : ℝ) := Nat.one_le_cast.mpr (hd_ge1 i)
      dsimp only [d]; rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hinl : ∑ i : Fin r, ∑ v ∈ G.neighborFinset (.inl i),
        |(G.degree (.inl i) : ℝ) - (G.degree v : ℝ)| =
      (2 * ∑ i : Fin (r - 1), |(d ⟨i.val, by omega⟩ : ℝ) - (d ⟨i.val + 1, by omega⟩ : ℝ)|) +
        ∑ i : Fin r, (p i : ℝ) * ((d i : ℝ) - 1) := by
    have hsplit : ∀ i : Fin r,
        (∑ v ∈ G.neighborFinset (.inl i), |(G.degree (.inl i) : ℝ) - (G.degree v : ℝ)|) =
          (∑ j ∈ (SimpleGraph.pathGraph r).neighborFinset i, |(d i : ℝ) - (d j : ℝ)|) +
            (p i : ℝ) * ((d i : ℝ) - 1) := fun i ↦ by
      have hnb : G.neighborFinset (.inl i) = Finset.univ.filter (fun v ↦ G.Adj (.inl i) v) := by
        ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [hnb, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
      have hspine_i : (∑ j : Fin r, if G.Adj (.inl i) (.inl j) then
            |(G.degree (.inl i) : ℝ) - (G.degree (.inl j) : ℝ)| else 0) =
          ∑ j ∈ (SimpleGraph.pathGraph r).neighborFinset i, |(d i : ℝ) - (d j : ℝ)| := by
        have hpf : (SimpleGraph.pathGraph r).neighborFinset i =
            Finset.univ.filter (fun j : Fin r ↦ (SimpleGraph.pathGraph r).Adj i j) := by
          ext j; simp [SimpleGraph.mem_neighborFinset]
        rw [hpf, Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [G, d]
      have hleaf_i : (∑ j : Fin r, ∑ k : Fin (p j), if G.Adj (.inl i) (.inr ⟨j, k⟩) then
            |(G.degree (.inl i) : ℝ) - (G.degree (.inr ⟨j, k⟩) : ℝ)| else 0) =
          (p i : ℝ) * ((d i : ℝ) - 1) := by
        have hj : ∀ j : Fin r, (∑ k : Fin (p j), if G.Adj (.inl i) (.inr ⟨j, k⟩) then
              |(G.degree (.inl i) : ℝ) - (G.degree (.inr ⟨j, k⟩) : ℝ)| else 0) =
            if i = j then (p i : ℝ) * ((d i : ℝ) - 1) else 0 := fun j ↦ by
          split_ifs with hij
          · subst hij
            have hterm : ∀ k : Fin (p i), (if G.Adj (.inl i) (.inr ⟨i, k⟩) then
                  |(G.degree (.inl i) : ℝ) - (G.degree (.inr ⟨i, k⟩) : ℝ)| else 0) =
                (d i : ℝ) - 1 := fun k ↦ by
              have hadj : G.Adj (.inl i) (.inr ⟨i, k⟩) := rfl
              simp only [hadj, ite_true]
              rw [show G.degree (.inr ⟨i, k⟩) = 1 from
                SimpleGraph.degree_caterpillarGraph_inr p i k, Nat.cast_one]
              have hd1 : (1 : ℝ) ≤ (d i : ℝ) := Nat.one_le_cast.mpr (hd_ge1 i)
              dsimp only [d]; exact abs_of_nonneg (by linarith)
            simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          · exact Finset.sum_eq_zero fun k _ ↦ by
              simp [show ¬ G.Adj (.inl i) (.inr ⟨j, k⟩) by simp [G, hij]]
        simp_rw [hj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hspine_i, hleaf_i]
    simp_rw [hsplit, Finset.sum_add_distrib]; congr 1
    exact sum_pathGraph_adj (by omega) (fun i j ↦ |(d i : ℝ) - (d j : ℝ)|)
      (fun _ _ ↦ abs_sub_comm _ _)
  have hleaf_sum : ∑ i : Fin r, (p i : ℝ) * ((d i : ℝ) - 1) =
      ((d ⟨r - 1, by omega⟩ : ℝ) - 1) ^ 2 + ((d ⟨0, by omega⟩ : ℝ) - 1) ^ 2 +
        ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r),
          ((d i : ℝ) - 1) * ((d i : ℝ) - 2) := by
    rw [sum_fin_split_endpoints hr (fun i ↦ (p i : ℝ) * ((d i : ℝ) - 1))]
    have hp0 : (p ⟨0, by omega⟩ : ℝ) = (d ⟨0, by omega⟩ : ℝ) - 1 := by
      have hcast : (d ⟨0, by omega⟩ : ℝ) = (p ⟨0, by omega⟩ : ℝ) + 1 := by
        dsimp [d, G]
        exact_mod_cast SimpleGraph.degree_caterpillarGraph_inl_of_endpoint p hr
          (i := ⟨0, by omega⟩) (Or.inl rfl)
      linarith
    have hpr : (p ⟨r - 1, by omega⟩ : ℝ) = (d ⟨r - 1, by omega⟩ : ℝ) - 1 := by
      have hcast : (d ⟨r - 1, by omega⟩ : ℝ) = (p ⟨r - 1, by omega⟩ : ℝ) + 1 := by
        dsimp [d, G]
        exact_mod_cast SimpleGraph.degree_caterpillarGraph_inl_of_endpoint p hr
          (i := ⟨r - 1, by omega⟩) (Or.inr (by dsimp; omega))
      linarith
    have hint : ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r),
          (p i : ℝ) * ((d i : ℝ) - 1) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r),
          ((d i : ℝ) - 1) * ((d i : ℝ) - 2) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi0, hir⟩ := (Finset.mem_filter.mp hi).2
      have hcast : (d i : ℝ) = (p i : ℝ) + 2 := by
        dsimp [d, G]; exact_mod_cast SimpleGraph.degree_caterpillarGraph_inl_of_interior p hi0 hir
      rw [show (p i : ℝ) = (d i : ℝ) - 2 by linarith]; ring
    rw [hp0, hpr, hint]; ring
  rw [hinl, hinr, hleaf_sum] at hdouble; linarith

/-- Every valid spine-degree profile lives on a spine of length `2 ≤ r`. -/
theorem IsValidSpineDeg.two_le {r : ℕ} {d : Fin r → ℕ} (hd : IsValidSpineDeg d) : 2 ≤ r :=
  (isValidSpineDeg_iff.mp hd).1

/-- Exact Albertson irregularity formula for `caterpillarOfSpineDeg d` under
`hd : IsValidSpineDeg d`. -/
theorem albertsonIrregularity_caterpillarOfSpineDeg {r : ℕ} {d : Fin r → ℕ}
    (hd : IsValidSpineDeg d) :
    (caterpillarOfSpineDeg d).albertsonIrregularity =
      ((d ⟨r - 1, by have := hd.two_le; omega⟩ : ℝ) - 1) ^ 2 +
        ((d ⟨0, by have := hd.two_le; omega⟩ : ℝ) - 1) ^ 2 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r),
          ((d i : ℝ) - 1) * ((d i : ℝ) - 2)) +
        ∑ i : Fin (r - 1),
          |(d ⟨i.val, by have := hd.two_le; omega⟩ : ℝ) -
            (d ⟨i.val + 1, by have := hd.two_le; omega⟩ : ℝ)| := by
  simpa only [← caterpillarOfSpineDeg_def, hd.degree_caterpillarOfSpineDeg_inl] using
    albertsonIrregularity_caterpillarGraph hd.two_le (spineLeafCount d)

/-- Permutation-separation identity for `caterpillarOfSpineDeg d`. -/
theorem albertsonIrregularity_caterpillarOfSpineDeg_eq_sum_sub {r : ℕ} {d : Fin r → ℕ}
    (hd : IsValidSpineDeg d) :
    (caterpillarOfSpineDeg d).albertsonIrregularity =
      (∑ i : Fin r, ((d i : ℝ) - 1) * ((d i : ℝ) - 2)) - 2 +
        ((d ⟨0, by have := hd.two_le; omega⟩ : ℝ) +
          (d ⟨r - 1, by have := hd.two_le; omega⟩ : ℝ) +
          ∑ i : Fin (r - 1),
            |(d ⟨i.val, by have := hd.two_le; omega⟩ : ℝ) -
              (d ⟨i.val + 1, by have := hd.two_le; omega⟩ : ℝ)|) := by
  rw [albertsonIrregularity_caterpillarOfSpineDeg hd,
    sum_fin_split_endpoints hd.two_le (fun i ↦ ((d i : ℝ) - 1) * ((d i : ℝ) - 2))]; ring

private lemma sum_spine_invariant_comp_perm {r : ℕ} (d : Fin r → ℕ) (π : Equiv.Perm (Fin r)) :
    ∑ i : Fin r, (((d ∘ π) i : ℝ) - 1) * (((d ∘ π) i : ℝ) - 2) =
      ∑ i : Fin r, ((d i : ℝ) - 1) * ((d i : ℝ) - 2) :=
  Equiv.sum_comp π (fun k ↦ ((d k : ℝ) - 1) * ((d k : ℝ) - 2))

end CaterpillarFormula

/-! ### 2. Monotone Spine Order Minimizes Albertson Index -/

section MonotoneMinimization

private lemma sum_fin_sub_one_telescoping {r : ℕ} (hr : 2 ≤ r) (x : Fin r → ℝ) :
    ∑ i : Fin (r - 1), (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩) =
      x ⟨r - 1, by omega⟩ - x ⟨0, by omega⟩ := by
  let f : ℕ → ℝ := fun k ↦ if hk : k < r then x ⟨k, hk⟩ else 0
  have h1 : ∑ i : Fin (r - 1), (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩) =
      ∑ k ∈ Finset.range (r - 1), (f (k + 1) - f k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ f (k + 1) - f k)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [f, show i.val + 1 < r by omega, show i.val < r by omega]
  rw [h1, Finset.sum_range_sub f (r - 1)]
  simp [f, show r - 1 < r by omega, show 0 < r by omega]

private lemma abs_sub_le_sum_Ico (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    |f b - f a| ≤ ∑ i ∈ Finset.Ico a b, |f i - f (i + 1)| := by
  induction b with
  | zero => rcases Nat.eq_zero_of_le_zero hab with rfl; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega)]
      have htri : |f (b + 1) - f a| ≤ |f b - f a| + |f b - f (b + 1)| := by
        calc |f (b + 1) - f a| = |(f b - f a) - (f b - f (b + 1))| := by ring_nf
          _ ≤ |f b - f a| + |f b - f (b + 1)| := abs_sub _ _
      exact htri.trans (add_le_add (ih (by omega)) le_rfl)

private lemma two_mul_apply_le_endpoints_add_abs_sum {r : ℕ} (hr : 2 ≤ r) (x : Fin r → ℝ)
    (k : Fin r) :
    2 * x k ≤ x ⟨0, by omega⟩ + x ⟨r - 1, by omega⟩ +
      ∑ i : Fin (r - 1), |x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩| := by
  let f : ℕ → ℝ := fun n ↦ if hn : n < r then x ⟨n, hn⟩ else 0
  have hleft : f k.val - f 0 ≤ ∑ i ∈ Finset.Ico 0 k.val, |f i - f (i + 1)| :=
    (le_abs_self _).trans (abs_sub_le_sum_Ico f (Nat.zero_le _))
  have hright : f k.val - f (r - 1) ≤ ∑ i ∈ Finset.Ico k.val (r - 1), |f i - f (i + 1)| :=
    (by rw [abs_sub_comm]; exact le_abs_self _ : f k.val - f (r - 1) ≤ |f (r - 1) - f k.val|).trans
      (abs_sub_le_sum_Ico f (Nat.le_sub_one_of_lt k.isLt))
  have hpart : (∑ i ∈ Finset.Ico 0 k.val, |f i - f (i + 1)|) +
        (∑ i ∈ Finset.Ico k.val (r - 1), |f i - f (i + 1)|) =
      ∑ i ∈ Finset.range (r - 1), |f i - f (i + 1)| := by
    rw [Finset.sum_Ico_consecutive _ (Nat.zero_le _) (Nat.le_sub_one_of_lt k.isLt),
      Nat.Ico_zero_eq_range]
  have hsum : ∑ i ∈ Finset.range (r - 1), |f i - f (i + 1)| =
      ∑ i : Fin (r - 1), |x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩| := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ |f i - f (i + 1)|)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [f, show i.val < r by omega, show i.val + 1 < r by omega]
  have hf0 : f 0 = x ⟨0, by omega⟩ := by simp [f, show 0 < r by omega]
  have hfr : f (r - 1) = x ⟨r - 1, by omega⟩ := by simp [f, show r - 1 < r by omega]
  have hfk : f k.val = x k := by simp [f, k.isLt]
  linarith

/-- Exact closed form for `caterpillarOfSpineDeg d` when `d` is monotone (`Monotone d`). -/
theorem albertsonIrregularity_caterpillarOfSpineDeg_of_monotone {r : ℕ} {d : Fin r → ℕ}
    (hd : IsValidSpineDeg d) (hmono : Monotone d) :
    (caterpillarOfSpineDeg d).albertsonIrregularity =
      (∑ i : Fin r, ((d i : ℝ) - 1) * ((d i : ℝ) - 2)) - 2 +
        2 * (d ⟨r - 1, by have := hd.two_le; omega⟩ : ℝ) := by
  have hr := hd.two_le; rw [albertsonIrregularity_caterpillarOfSpineDeg_eq_sum_sub hd]
  have habs : ∑ i : Fin (r - 1),
        |(d ⟨i.val, by omega⟩ : ℝ) - (d ⟨i.val + 1, by omega⟩ : ℝ)| =
      (d ⟨r - 1, by omega⟩ : ℝ) - (d ⟨0, by omega⟩ : ℝ) := by
    rw [show ∑ i : Fin (r - 1), |(d ⟨i.val, by omega⟩ : ℝ) - (d ⟨i.val + 1, by omega⟩ : ℝ)| =
        ∑ i : Fin (r - 1), ((d ⟨i.val + 1, by omega⟩ : ℝ) - (d ⟨i.val, by omega⟩ : ℝ)) from
      Finset.sum_congr rfl fun i _ ↦ by
        have hle : (d ⟨i.val, by omega⟩ : ℝ) ≤ (d ⟨i.val + 1, by omega⟩ : ℝ) :=
          Nat.cast_le.mpr (hmono (Fin.mk_le_mk.mpr (by omega)))
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)],
      sum_fin_sub_one_telescoping hr (fun k ↦ (d k : ℝ))]
  rw [habs]; ring

/-- Endpoint-split closed form for `caterpillarOfSpineDeg d` when `d` is monotone. -/
theorem albertsonIrregularity_caterpillarOfSpineDeg_of_monotone_endpoints {r : ℕ} {d : Fin r → ℕ}
    (hd : IsValidSpineDeg d) (hmono : Monotone d) :
    (caterpillarOfSpineDeg d).albertsonIrregularity =
      ((d ⟨0, by have := hd.two_le; omega⟩ : ℝ) - 1) ^ 2 +
        ((d ⟨r - 1, by have := hd.two_le; omega⟩ : ℝ) - 1) ^ 2 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r),
          ((d i : ℝ) - 1) * ((d i : ℝ) - 2)) +
        |(d ⟨r - 1, by have := hd.two_le; omega⟩ : ℝ) -
          (d ⟨0, by have := hd.two_le; omega⟩ : ℝ)| := by
  have hr := hd.two_le
  rw [albertsonIrregularity_caterpillarOfSpineDeg_of_monotone hd hmono,
    sum_fin_split_endpoints hr (fun i ↦ ((d i : ℝ) - 1) * ((d i : ℝ) - 2))]
  have hle : (d ⟨0, by omega⟩ : ℝ) ≤ (d ⟨r - 1, by omega⟩ : ℝ) :=
    Nat.cast_le.mpr (hmono (Fin.mk_le_mk.mpr (by omega)))
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring

private lemma isValidSpineDeg_rev {r : ℕ} {d : Fin r → ℕ} (hd : IsValidSpineDeg d) :
    IsValidSpineDeg (d ∘ Fin.revPerm) := by
  obtain ⟨hr, hd2⟩ := isValidSpineDeg_iff.mp hd
  refine isValidSpineDeg_iff.mpr ⟨hr, fun i ↦ ?_⟩
  have hi := i.isLt; have h := hd2 i.rev
  have hrev : i.rev.val = r - (i.val + 1) := Fin.val_rev i
  exact ⟨fun h1 ↦ h.1 (by omega), fun h1 h2 ↦ h.2 (by omega) (by omega)⟩

private lemma albertsonIrregularity_caterpillarOfSpineDeg_rev {r : ℕ} {d : Fin r → ℕ}
    (hd : IsValidSpineDeg d) (hdrev : IsValidSpineDeg (d ∘ Fin.revPerm)) :
    (caterpillarOfSpineDeg (d ∘ Fin.revPerm)).albertsonIrregularity =
      (caterpillarOfSpineDeg d).albertsonIrregularity := by
  have hr := hd.two_le
  rw [albertsonIrregularity_caterpillarOfSpineDeg_eq_sum_sub hdrev,
    albertsonIrregularity_caterpillarOfSpineDeg_eq_sum_sub hd, sum_spine_invariant_comp_perm]
  have hr0 : Fin.revPerm (⟨0, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev])
  have hrr : Fin.revPerm (⟨r - 1, by omega⟩ : Fin r) = ⟨0, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  have habs : ∑ i : Fin (r - 1),
        |(d (Fin.revPerm ⟨i.val, by omega⟩) : ℝ) -
          (d (Fin.revPerm ⟨i.val + 1, by omega⟩) : ℝ)| =
      ∑ i : Fin (r - 1), |(d ⟨i.val, by omega⟩ : ℝ) - (d ⟨i.val + 1, by omega⟩ : ℝ)| := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin (r - 1) ↦
      |(d ⟨i.val, by omega⟩ : ℝ) - (d ⟨i.val + 1, by omega⟩ : ℝ)|)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := i.isLt
    have ha : (⟨(Fin.revPerm i).val, by omega⟩ : Fin r) = Fin.revPerm ⟨i.val + 1, by omega⟩ :=
      Fin.ext (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega)
    have hb : (⟨(Fin.revPerm i).val + 1, by omega⟩ : Fin r) = Fin.revPerm ⟨i.val, by omega⟩ :=
      Fin.ext (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega)
    rw [ha, hb, abs_sub_comm]
  dsimp only [Function.comp_apply]; rw [hr0, hrr, habs]; ring

/-- Exact closed form for `caterpillarOfSpineDeg d` when `d` is antitone (`Antitone d`). -/
theorem albertsonIrregularity_caterpillarOfSpineDeg_of_antitone {r : ℕ} {d : Fin r → ℕ}
    (hd : IsValidSpineDeg d) (hanti : Antitone d) :
    (caterpillarOfSpineDeg d).albertsonIrregularity =
      (∑ i : Fin r, ((d i : ℝ) - 1) * ((d i : ℝ) - 2)) - 2 +
        2 * (d ⟨0, by have := hd.two_le; omega⟩ : ℝ) := by
  have hr := hd.two_le; have hdrev := isValidSpineDeg_rev hd
  have hmono : Monotone (d ∘ Fin.revPerm) := fun a b hab ↦ hanti (Fin.rev_le_rev.mpr hab)
  rw [← albertsonIrregularity_caterpillarOfSpineDeg_rev hd hdrev,
    albertsonIrregularity_caterpillarOfSpineDeg_of_monotone hdrev hmono,
    sum_spine_invariant_comp_perm]
  dsimp only [Function.comp_apply]
  rw [show Fin.revPerm (⟨r - 1, by omega⟩ : Fin r) = ⟨0, by omega⟩ from
    Fin.ext (by simp [Fin.val_rev]; omega)]

/-- Endpoint-split closed form for `caterpillarOfSpineDeg d` when `d` is antitone. -/
theorem albertsonIrregularity_caterpillarOfSpineDeg_of_antitone_endpoints {r : ℕ} {d : Fin r → ℕ}
    (hd : IsValidSpineDeg d) (hanti : Antitone d) :
    (caterpillarOfSpineDeg d).albertsonIrregularity =
      ((d ⟨0, by have := hd.two_le; omega⟩ : ℝ) - 1) ^ 2 +
        ((d ⟨r - 1, by have := hd.two_le; omega⟩ : ℝ) - 1) ^ 2 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 0 < i.val ∧ i.val + 1 < r),
          ((d i : ℝ) - 1) * ((d i : ℝ) - 2)) +
        |(d ⟨r - 1, by have := hd.two_le; omega⟩ : ℝ) -
          (d ⟨0, by have := hd.two_le; omega⟩ : ℝ)| := by
  have hr := hd.two_le
  rw [albertsonIrregularity_caterpillarOfSpineDeg_of_antitone hd hanti,
    sum_fin_split_endpoints hr (fun i ↦ ((d i : ℝ) - 1) * ((d i : ℝ) - 2))]
  have hle : (d ⟨r - 1, by omega⟩ : ℝ) ≤ (d ⟨0, by omega⟩ : ℝ) :=
    Nat.cast_le.mpr (hanti (Fin.mk_le_mk.mpr (by omega)))
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; ring

/-- Universal minimality over all spine permutations for monotone sequences. -/
theorem albertsonIrregularity_caterpillarOfSpineDeg_le_comp_perm_of_monotone {r : ℕ} (hr : 2 ≤ r)
    {d : Fin r → ℕ} (hd : ∀ i, 2 ≤ d i) (hmono : Monotone d) (π : Equiv.Perm (Fin r)) :
    (caterpillarOfSpineDeg d).albertsonIrregularity ≤
      (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity := by
  have hvd := isValidSpineDeg_of_two_le hr hd; have hvπ := isValidSpineDeg_comp_perm hr hd π
  rw [albertsonIrregularity_caterpillarOfSpineDeg_of_monotone hvd hmono,
    albertsonIrregularity_caterpillarOfSpineDeg_eq_sum_sub hvπ, sum_spine_invariant_comp_perm]
  have htri := two_mul_apply_le_endpoints_add_abs_sum hr (fun i ↦ (d (π i) : ℝ))
    (π.symm ⟨r - 1, by omega⟩)
  simp only [Equiv.apply_symm_apply] at htri; dsimp only [Function.comp_apply]; linarith

/-- Universal minimality over all spine permutations for antitone sequences. -/
theorem albertsonIrregularity_caterpillarOfSpineDeg_le_comp_perm_of_antitone {r : ℕ} (hr : 2 ≤ r)
    {d : Fin r → ℕ} (hd : ∀ i, 2 ≤ d i) (hanti : Antitone d) (π : Equiv.Perm (Fin r)) :
    (caterpillarOfSpineDeg d).albertsonIrregularity ≤
      (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity := by
  have hvd := isValidSpineDeg_of_two_le hr hd; have hvπ := isValidSpineDeg_comp_perm hr hd π
  rw [albertsonIrregularity_caterpillarOfSpineDeg_of_antitone hvd hanti,
    albertsonIrregularity_caterpillarOfSpineDeg_eq_sum_sub hvπ, sum_spine_invariant_comp_perm]
  have htri := two_mul_apply_le_endpoints_add_abs_sum hr (fun i ↦ (d (π i) : ℝ))
    (π.symm ⟨0, by omega⟩)
  simp only [Equiv.apply_symm_apply] at htri; dsimp only [Function.comp_apply]; linarith

end MonotoneMinimization

end Papers.arxiv_2503_12909
