module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Allen, Julia Böttcher, Jasmin Katz,
   "Bounds for Hypergraph Universality", arXiv:2511.23341, https://arxiv.org/abs/2511.23341.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23341.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Counterexample to Literal Theorem 1.2 (`arXiv:2511.23341`)

Formal disproof of the literal lower-bound statement of Theorem 1.2 (`thm:lower_bd`,
`main.tex:122-124`) from Allen, Böttcher, and Katz, *Bounds for Hypergraph Universality*
(`arXiv:2511.23341`), under standard Lean axioms only. For `r = 500`, `D = 1`, and every
`n ≥ 500`, we construct a `500`-uniform hypergraph on `120 * n` vertices universal for
`ℋ^{(500)}_{501}(n, 1)` with strictly fewer than `(1 / (100 * 500^2 * 1)) * n^(500 - 1)` edges
via a permutation expander, Friedman–Pippenger binary-forest embedding, `1`-degenerate
binarization, and power-graph hypergraph lifting.
-/

public section

namespace Papers.arxiv_2511_23341

open Finset

/-! ### Part 1: Permutation Expander via Finite Counting -/

/-- Simple graph on `Fin N` formed by the undirected union of `15` permutations. -/
private def permGraph {N : ℕ} (π : Fin 15 → Equiv.Perm (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ ∃ i : Fin 15, π i u = v ∨ π i v = u
  symm := ⟨fun _ _ ⟨hne, i, h⟩ => ⟨hne.symm, i, h.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Closed neighborhood `X ∪ N_G(X)` of a vertex set `X` in a finite simple graph `G`. -/
private def closedNhd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset V :=
  univ.filter fun v => v ∈ X ∨ ∃ u ∈ X, G.Adj u v

private lemma mem_closedNhd_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {v : V} :
    v ∈ closedNhd G X ↔ v ∈ X ∨ ∃ u ∈ X, G.Adj u v := by simp [closedNhd]

private lemma closedNhd_union {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    closedNhd G (X ∪ Y) = closedNhd G X ∪ closedNhd G Y := by
  ext v; simp only [mem_closedNhd_iff, mem_union]
  constructor
  · rintro ((h | h) | ⟨u, hu | hu, ha⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr ⟨u, hu, ha⟩)
    · exact Or.inr (Or.inr ⟨u, hu, ha⟩)
  · rintro ((h | ⟨u, hu, ha⟩) | (h | ⟨u, hu, ha⟩))
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨u, Or.inl hu, ha⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨u, Or.inr hu, ha⟩

private lemma closedNhd_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V} (h : X ⊆ Y) :
    closedNhd G X ⊆ closedNhd G Y := fun _ hv => by
  rcases mem_closedNhd_iff.mp hv with hvX | ⟨u, huX, ha⟩
  · exact mem_closedNhd_iff.mpr (Or.inl (h hvX))
  · exact mem_closedNhd_iff.mpr (Or.inr ⟨u, h huX, ha⟩)

private lemma card_closedNhd_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : ∀ u : V, (G.neighborFinset u).card ≤ Δ) (X : Finset V) :
    (closedNhd G X).card ≤ (Δ + 1) * X.card := by
  have hsub : closedNhd G X ⊆ X.biUnion (fun u => insert u (G.neighborFinset u)) := fun v hv => by
    rw [mem_biUnion]
    rcases mem_closedNhd_iff.mp hv with hvX | ⟨u, huX, ha⟩
    · exact ⟨v, hvX, mem_insert_self _ _⟩
    · exact ⟨u, huX, mem_insert_of_mem ((G.mem_neighborFinset u v).mpr ha)⟩
  calc (closedNhd G X).card ≤ ∑ u ∈ X, (insert u (G.neighborFinset u)).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _u ∈ X, (Δ + 1) := sum_le_sum fun u _ =>
        (card_insert_le u _).trans (Nat.add_le_add_right (hdeg u) 1)
    _ = (Δ + 1) * X.card := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma permGraph_deg_le {N : ℕ} (π : Fin 15 → Equiv.Perm (Fin N))
    [DecidableRel (permGraph π).Adj] (u : Fin N) :
    ((permGraph π).neighborFinset u).card ≤ 30 := by
  have hsub : (permGraph π).neighborFinset u ⊆
      (univ.image fun i : Fin 15 => π i u) ∪ (univ.image fun i : Fin 15 => (π i).symm u) := by
    intro v hv
    rcases ((permGraph π).mem_neighborFinset u v |>.mp hv).2 with ⟨i, h1 | h2⟩
    · exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, h1⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, by rw [← h2, Equiv.symm_apply_apply]⟩)
  have h1 : (univ.image fun i : Fin 15 => π i u).card ≤ 15 := card_image_le.trans (by simp)
  have h2 : (univ.image fun i : Fin 15 => (π i).symm u).card ≤ 15 := card_image_le.trans (by simp)
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans (by omega)

private lemma card_badPerm_le {N : ℕ} (X Y : Finset (Fin N)) :
    (univ.filter fun σ : Equiv.Perm (Fin N) => X.image σ ⊆ Y).card ≤
      Y.card.descFactorial X.card * (N - X.card).factorial := by
  classical
  let bad := univ.filter fun σ : Equiv.Perm (Fin N) => X.image σ ⊆ Y
  let ext (f : {x // x ∈ X} ↪ {y // y ∈ Y}) : Finset (Equiv.Perm (Fin N)) :=
    univ.filter fun σ => ∀ x : {x // x ∈ X}, σ x.1 = (f x).1
  have hcover : bad ⊆ univ.biUnion ext := fun σ hσ =>
    mem_biUnion.mpr ⟨⟨fun x => ⟨σ x.1, (mem_filter.mp hσ).2 (mem_image_of_mem σ x.2)⟩,
      fun _ _ h => Subtype.ext (σ.injective (congrArg Subtype.val h))⟩,
      mem_univ _, mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩⟩
  have hext_le : ∀ f : {x // x ∈ X} ↪ {y // y ∈ Y}, (ext f).card ≤ (N - X.card).factorial := by
    intro f
    rcases (ext f).eq_empty_or_nonempty with hemp | ⟨σ₀, hσ₀⟩
    · simp [hemp]
    · have hσ₀' : ∀ x : {x // x ∈ X}, σ₀ x.1 = (f x).1 := (mem_filter.mp hσ₀).2
      have hfix : ∀ σ ∈ ext f, ∀ x, x ∈ X → (σ₀⁻¹ * σ) x = x := fun σ hσ x hx => by
        simp [Equiv.Perm.mul_apply, (mem_filter.mp hσ).2 ⟨x, hx⟩, ← hσ₀' ⟨x, hx⟩]
      have hiff : ∀ σ ∈ ext f, ∀ x, x ∉ X ↔ (σ₀⁻¹ * σ) x ∉ X := fun σ hσ x =>
        ⟨fun hx hm => hx ((σ₀⁻¹ * σ).injective (hfix σ hσ _ hm) ▸ hm),
          fun hn hx => hn ((hfix σ hσ x hx).symm ▸ hx)⟩
      let g : ∀ σ, σ ∈ ext f → Equiv.Perm {x : Fin N // x ∉ X} :=
        fun σ hσ => (σ₀⁻¹ * σ).subtypePerm fun x => (hiff σ hσ x).symm
      have hcard_le : (ext f).card ≤ Fintype.card (Equiv.Perm {x : Fin N // x ∉ X}) := by
        refine card_le_card_of_injOn (fun σ => if h : σ ∈ ext f then g σ h else 1)
          (fun _ _ => mem_univ _) fun σ₁ hσ₁ σ₂ hσ₂ hEq => ?_
        have h1 : σ₁ ∈ ext f := mem_coe.mp hσ₁
        have h2 : σ₂ ∈ ext f := mem_coe.mp hσ₂
        simp only [h1, h2, ↓reduceDIte] at hEq
        refine Equiv.ext fun x => ?_
        by_cases hx : x ∈ X
        · rw [(mem_filter.mp h1).2 ⟨x, hx⟩, (mem_filter.mp h2).2 ⟨x, hx⟩]
        · have hs := congrArg (fun p : Equiv.Perm {y // y ∉ X} => (p ⟨x, hx⟩).1) hEq
          simp only [g, Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply] at hs
          exact σ₀⁻¹.injective hs
      have hsc : Fintype.card {x : Fin N // x ∉ X} = N - X.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      simpa [Fintype.card_perm, hsc] using hcard_le
  calc bad.card ≤ ∑ f : {x // x ∈ X} ↪ {y // y ∈ Y}, (ext f).card :=
        (card_le_card hcover).trans card_biUnion_le
    _ ≤ ∑ _f : {x // x ∈ X} ↪ {y // y ∈ Y}, (N - X.card).factorial :=
        sum_le_sum fun f _ => hext_le f
    _ = Y.card.descFactorial X.card * (N - X.card).factorial := by
        rw [sum_const, card_univ, smul_eq_mul, Fintype.card_embedding_eq,
          Fintype.card_coe, Fintype.card_coe]

private lemma descFactorial_mul_pow_le {a N k : ℕ} (haN : a ≤ N) :
    a.descFactorial k * N ^ k ≤ a ^ k * N.descFactorial k := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
    show N ^ k = ∏ _j ∈ range k, N by rw [prod_const, card_range],
    show a ^ k = ∏ _j ∈ range k, a by rw [prod_const, card_range],
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine Finset.prod_le_prod fun j _ => ?_
  by_cases hja : j ≤ a
  · have hjN : j ≤ N := hja.trans haN; zify [hja, hjN]; nlinarith
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hja)]

private lemma sum_half_pow_lt_one (M : ℕ) : ∑ k ∈ Icc 1 M, ((1 : ℝ) / 2) ^ k < 1 := by
  have hc : ∀ M : ℕ, ∑ k ∈ Icc 1 M, ((1 : ℝ) / 2) ^ k = 1 - ((1 : ℝ) / 2) ^ M := fun M => by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) by ext x; simp; omega,
        sum_insert (by simp), ih]; ring
  rw [hc M]
  have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ M := by positivity
  linarith

private lemma exists_permutation_expander {m N : ℕ} (hm : 1 ≤ m) (hN : N = 40 * m) :
    ∃ π : Fin 15 → Equiv.Perm (Fin N),
      (∀ [DecidableRel (permGraph π).Adj] (u : Fin N), ((permGraph π).neighborFinset u).card ≤ 30) ∧
      (∀ [DecidableRel (permGraph π).Adj] (X : Finset (Fin N)),
        1 ≤ X.card → X.card ≤ 2 * m → 5 * X.card ≤ (closedNhd (permGraph π) X).card) := by
  classical
  let Ω := Fin 15 → Equiv.Perm (Fin N)
  have hcardΩ : Fintype.card Ω = (N.factorial) ^ 15 := by simp [Ω, Fintype.card_perm]
  let P (t : ℕ) : Finset (Finset (Fin N)) := (univ : Finset (Fin N)).powersetCard t
  let bad1 (X Y : Finset (Fin N)) : Finset (Equiv.Perm (Fin N)) :=
    univ.filter fun σ => X.image σ ⊆ Y
  let badXY (X Y : Finset (Fin N)) : Finset Ω := Fintype.piFinset fun _ : Fin 15 => bad1 X Y
  let badAll : Finset Ω :=
    (Icc 1 (2 * m)).biUnion fun k => (P k).biUnion fun X => (P (5 * k)).biUnion fun Y => badXY X Y
  have hbad_single : ∀ k ∈ Icc 1 (2 * m), ∀ X ∈ P k, ∀ Y ∈ P (5 * k),
      ((badXY X Y).card : ℝ) ≤ ((5 * (k : ℝ)) / (N : ℝ)) ^ (15 * k) * (Fintype.card Ω : ℝ) := by
    intro k hk X hX Y hY
    have hk1 := (mem_Icc.mp hk).1; have hk2 := (mem_Icc.mp hk).2
    have hXk := (mem_powersetCard.mp hX).2; have hY5k := (mem_powersetCard.mp hY).2
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac_eq : N.descFactorial k * (N - k).factorial = N.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial,
        Nat.choose_mul_factorial_mul_factorial (by omega)]
    have hnat : (bad1 X Y).card * N ^ k ≤ (5 * k) ^ k * N.factorial := by
      calc (bad1 X Y).card * N ^ k
          ≤ ((5 * k).descFactorial k * (N - k).factorial) * N ^ k := by
            have := card_badPerm_le X Y; rw [hXk, hY5k] at this; exact Nat.mul_le_mul_right _ this
        _ = ((5 * k).descFactorial k * N ^ k) * (N - k).factorial := by ring
        _ ≤ ((5 * k) ^ k * N.descFactorial k) * (N - k).factorial :=
            Nat.mul_le_mul_right _ (descFactorial_mul_pow_le (by omega))
        _ = (5 * k) ^ k * N.factorial := by rw [mul_assoc, hfac_eq]
    have hreal : ((bad1 X Y).card : ℝ) ≤ ((5 * (k : ℝ)) / (N : ℝ)) ^ k * (N.factorial : ℝ) := by
      have hc : ((bad1 X Y).card : ℝ) * (N : ℝ) ^ k ≤ (5 * (k : ℝ)) ^ k * (N.factorial : ℝ) := by
        exact_mod_cast hnat
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hN_pos k)]; exact hc
    have hpi : (badXY X Y).card = (bad1 X Y).card ^ 15 := by
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    rw [hpi, hcardΩ]; push_cast
    calc ((bad1 X Y).card : ℝ) ^ 15
        ≤ (((5 * (k : ℝ)) / (N : ℝ)) ^ k * (N.factorial : ℝ)) ^ 15 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hreal 15
      _ = ((5 * (k : ℝ)) / (N : ℝ)) ^ (15 * k) * (N.factorial : ℝ) ^ 15 := by
          rw [mul_pow, ← pow_mul, mul_comm k 15]
  have hterm_le : ∀ k ∈ Icc 1 (2 * m),
      (N.choose k : ℝ) * (N.choose (5 * k) : ℝ) * ((5 * (k : ℝ)) / (N : ℝ)) ^ (15 * k) ≤
        ((1 : ℝ) / 2) ^ k := by
    intro k hk
    have hk1 := (mem_Icc.mp hk).1; have hk2 := (mem_Icc.mp hk).2
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hch1 := choose_upper_bound (n := N) hk1
    have hch2 : (N.choose (5 * k) : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (5 * (k : ℝ))) ^ (5 * k) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using choose_upper_bound (n := N) (k := 5 * k) (by omega)
    have halg : (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k *
        (Real.exp 1 * (N : ℝ) / (5 * (k : ℝ))) ^ (5 * k) * ((5 * (k : ℝ)) / (N : ℝ)) ^ (15 * k) =
        ((Real.exp 1) ^ 6 * 5 ^ 10 * ((k : ℝ) / (N : ℝ)) ^ 9) ^ k := by
      rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]; congr 1; field_simp [hN_pos.ne', hk_pos.ne']
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hkN_le : (k : ℝ) / (N : ℝ) ≤ 1 / 20 := by
      rw [div_le_div_iff₀ hN_pos (by norm_num)]
      have : k * 20 ≤ 1 * N := by omega
      exact_mod_cast this
    have hbase : (Real.exp 1) ^ 6 * 5 ^ 10 * ((k : ℝ) / (N : ℝ)) ^ 9 ≤ 1 / 2 :=
      (by gcongr : (Real.exp 1) ^ 6 * 5 ^ 10 * ((k : ℝ) / (N : ℝ)) ^ 9 ≤
        3 ^ 6 * 5 ^ 10 * ((1 : ℝ) / 20) ^ 9).trans (by norm_num)
    calc (N.choose k : ℝ) * (N.choose (5 * k) : ℝ) * ((5 * (k : ℝ)) / (N : ℝ)) ^ (15 * k)
        ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k *
          (Real.exp 1 * (N : ℝ) / (5 * (k : ℝ))) ^ (5 * k) *
          ((5 * (k : ℝ)) / (N : ℝ)) ^ (15 * k) := by gcongr
      _ = ((Real.exp 1) ^ 6 * 5 ^ 10 * ((k : ℝ) / (N : ℝ)) ^ 9) ^ k := halg
      _ ≤ ((1 : ℝ) / 2) ^ k := pow_le_pow_left₀ (by positivity) hbase k
  have hbad_lt : (badAll.card : ℝ) < (Fintype.card Ω : ℝ) := by
    have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
      rw [hcardΩ]; exact Nat.cast_pos.mpr (pow_pos (Nat.factorial_pos N) 15)
    have h1 : badAll.card ≤ ∑ k ∈ Icc 1 (2 * m), ∑ X ∈ P k, ∑ Y ∈ P (5 * k), (badXY X Y).card :=
      card_biUnion_le.trans (sum_le_sum fun _ _ =>
        card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
    have h1r : (badAll.card : ℝ) ≤
        (∑ k ∈ Icc 1 (2 * m),
          (N.choose k : ℝ) * (N.choose (5 * k) : ℝ) * ((5 * (k : ℝ)) / (N : ℝ)) ^ (15 * k)) *
        (Fintype.card Ω : ℝ) := by
      rw [sum_mul]
      refine (Nat.cast_le.mpr h1 |>.trans ?_)
      push_cast
      refine sum_le_sum fun k hk => ?_
      calc ∑ X ∈ P k, ∑ Y ∈ P (5 * k), ((badXY X Y).card : ℝ)
          ≤ ∑ _X ∈ P k, ∑ _Y ∈ P (5 * k),
              (((5 * (k : ℝ)) / (N : ℝ)) ^ (15 * k) * (Fintype.card Ω : ℝ)) :=
            sum_le_sum fun X hX => sum_le_sum fun Y hY => hbad_single k hk X hX Y hY
        _ = (N.choose k : ℝ) * (N.choose (5 * k) : ℝ) *
              ((5 * (k : ℝ)) / (N : ℝ)) ^ (15 * k) * (Fintype.card Ω : ℝ) := by
            simp only [P, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hsum := (sum_le_sum fun k hk => hterm_le k hk).trans_lt (sum_half_pow_lt_one (2 * m))
    exact h1r.trans_lt (by simpa using mul_lt_mul_of_pos_right hsum hΩ_pos)
  have hbad_lt_nat : badAll.card < (univ : Finset Ω).card := by
    rw [card_univ]; exact_mod_cast hbad_lt
  obtain ⟨π, hπ⟩ : ((univ : Finset Ω) \ badAll).Nonempty := by
    rw [← card_pos, card_sdiff, inter_univ]; omega
  refine ⟨π, fun {_} u => permGraph_deg_le π u, fun {_} X hX1 hX2 => ?_⟩
  by_contra hlt; push Not at hlt
  obtain ⟨Y, hsubY, hYcard⟩ := exists_superset_card_eq (s := closedNhd (permGraph π) X)
    (le_of_lt hlt) (by rw [Fintype.card_fin]; omega)
  refine (mem_sdiff.mp hπ).2 (mem_biUnion.mpr ⟨X.card, mem_Icc.mpr ⟨hX1, hX2⟩,
    mem_biUnion.mpr ⟨X, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩,
      mem_biUnion.mpr ⟨Y, mem_powersetCard.mpr ⟨subset_univ _, hYcard⟩, ?_⟩⟩⟩)
  rw [Fintype.mem_piFinset]; intro i
  refine mem_filter.mpr ⟨mem_univ _, fun v hv => hsubY ?_⟩
  rcases mem_image.mp hv with ⟨u, huX, rfl⟩
  by_cases hEq : u = π i u
  · exact mem_closedNhd_iff.mpr (Or.inl (hEq ▸ huX))
  · exact mem_closedNhd_iff.mpr (Or.inr ⟨u, huX, hEq, i, Or.inl rfl⟩)

/-! ### Part 2: Friedman–Pippenger Tree-Forest Embedding -/

/-- Degree of vertex `j : Fin t` in the induced forest on `Fin t` given by `par`. -/
private def forestDeg {k : ℕ} (par : Fin k → Option (Fin k)) (t : ℕ) (ht : t ≤ k)
    (j : Fin t) : ℕ :=
  (if (par (j.castLE ht)).isSome then 1 else 0) +
    (univ.filter fun i : Fin t => par (i.castLE ht) = some (j.castLE ht)).card

private lemma forestDeg_le_three {k : ℕ} (par : Fin k → Option (Fin k))
    (hchild : ∀ j : Fin k, (univ.filter fun i => par i = some j).card ≤ 2)
    {t : ℕ} (ht : t ≤ k) (j : Fin t) : forestDeg par t ht j ≤ 3 := by
  have h1 : (if (par (j.castLE ht)).isSome then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h2 : (univ.filter fun i : Fin t => par (i.castLE ht) = some (j.castLE ht)).card ≤
      (univ.filter fun i : Fin k => par i = some (j.castLE ht)).card :=
    card_le_card_of_injOn (Fin.castLE ht)
      (fun i hi => by simpa using hi) (fun _ _ _ _ h => Fin.castLE_injective ht h)
  have h3 := hchild (j.castLE ht); unfold forestDeg; omega

private lemma forestDeg_last {k : ℕ} (par : Fin k → Option (Fin k))
    (hord : ∀ i j, par i = some j → j < i) {t : ℕ} (ht1 : t + 1 ≤ k) :
    forestDeg par (t + 1) ht1 (Fin.last t) = if (par ⟨t, ht1⟩).isSome then 1 else 0 := by
  have hempty : (univ.filter fun i : Fin (t + 1) =>
      par (i.castLE ht1) = some ((Fin.last t).castLE ht1)) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun i hi => by
      have : t < i.val := hord (i.castLE ht1) ((Fin.last t).castLE ht1) (mem_filter.mp hi).2
      omega
  unfold forestDeg; rw [hempty, card_empty, add_zero]; rfl

private lemma forestDeg_castSucc {k : ℕ} (par : Fin k → Option (Fin k))
    {t : ℕ} (ht1 : t + 1 ≤ k) (j : Fin t) :
    forestDeg par (t + 1) ht1 j.castSucc =
      forestDeg par t (Nat.le_of_succ_le ht1) j +
        if par ⟨t, ht1⟩ = some (j.castLE (Nat.le_of_succ_le ht1)) then 1 else 0 := by
  have ht : t ≤ k := Nat.le_of_succ_le ht1
  let A := univ.filter fun i : Fin t => par (i.castLE ht) = some (j.castLE ht)
  let B := univ.filter fun i : Fin (t + 1) => par (i.castLE ht1) = some (j.castSucc.castLE ht1)
  have hnot : Fin.last t ∉ A.image Fin.castSucc := fun h => by
    rcases mem_image.mp h with ⟨a, _, ha⟩; have := congrArg Fin.val ha; simp at this; omega
  have hB : B = if par ⟨t, ht1⟩ = some (j.castLE ht) then insert (Fin.last t) (A.image Fin.castSucc)
      else A.image Fin.castSucc := by
    ext i; refine Fin.lastCases ?_ (fun a => ?_) i
    · split_ifs with h
      · simp [B, Fin.castLE, h]
      · simp only [B, mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun h' => absurd h' h,
          fun ⟨a, _, ha⟩ => absurd (congrArg Fin.val ha) (by simp; omega)⟩
    · have hne : a.castSucc ≠ Fin.last t := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      split_ifs <;> simp [B, A, hne, Fin.castLE, Fin.castSucc_inj]
  have hcardB : B.card = A.card + if par ⟨t, ht1⟩ = some (j.castLE ht) then 1 else 0 := by
    rw [hB]; split_ifs
    · rw [card_insert_of_notMem hnot, card_image_of_injective _ (Fin.castSucc_injective t)]
    · rw [card_image_of_injective _ (Fin.castSucc_injective t), add_zero]
  unfold forestDeg
  change (if (par (j.castLE ht)).isSome then 1 else 0) + B.card = _
  rw [hcardB]; dsimp only [A]; omega

private lemma snoc_inj_and_img {V : Type*} [DecidableEq V] {t : ℕ} {φ : Fin t → V} {y : V}
    (hinj : Function.Injective φ) (hy : y ∉ univ.image φ) :
    Function.Injective (Fin.snoc φ y : Fin (t + 1) → V) ∧
      univ.image (Fin.snoc φ y : Fin (t + 1) → V) = insert y (univ.image φ) := by
  refine ⟨fun a b => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
    · intro _; rfl
    · intro hab; simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd (hab ▸ mem_image_of_mem φ (mem_univ b')) hy
    · intro hab; simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd (hab.symm ▸ mem_image_of_mem φ (mem_univ a')) hy
    · intro hab; simp only [Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (hinj hab)
  · ext v; simp only [mem_image, mem_univ, true_and, mem_insert]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ Fin.lastCases (Or.inl (by simp)) (fun a' => Or.inr ⟨a', by simp⟩) a,
      fun h => h.elim (fun hv => ⟨Fin.last t, by simp [hv]⟩)
        fun ⟨a', ha⟩ => ⟨a'.castSucc, by simp [ha]⟩⟩

/-- Friedman–Pippenger embedding: any rooted-order binary forest on `k ≤ m` vertices embeds into
a graph of maximum degree `≤ 30` on `≥ 40 * m` vertices with `5`-fold expansion up to `2 * m`. -/
private theorem friedman_pippenger_embed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m k : ℕ}
    (hdeg : ∀ u : V, (G.neighborFinset u).card ≤ 30)
    (hcard : 40 * m ≤ Fintype.card V)
    (hexp : ∀ X : Finset V, 1 ≤ X.card → X.card ≤ 2 * m → 5 * X.card ≤ (closedNhd G X).card)
    (hk : k ≤ m) (par : Fin k → Option (Fin k))
    (hord : ∀ i j, par i = some j → j < i)
    (hchild : ∀ j : Fin k, (univ.filter fun i => par i = some j).card ≤ 2) :
    ∃ φ : Fin k → V, Function.Injective φ ∧ ∀ i j, par i = some j → G.Adj (φ i) (φ j) := by
  classical
  let mkW : ∀ (t : ℕ) (_ : t ≤ k), (Fin t → V) → V → ℤ := fun t ht φ x =>
    if h : ∃ j : Fin t, φ j = x then 4 - (forestDeg par t ht (Classical.choose h) : ℤ) else 4
  have hmkW_apply : ∀ {t : ℕ} (ht : t ≤ k) {φ : Fin t → V}, Function.Injective φ →
      ∀ j : Fin t, mkW t ht φ (φ j) = 4 - (forestDeg par t ht j : ℤ) := by
    intro t ht φ hinj j
    have hex : ∃ j' : Fin t, φ j' = φ j := ⟨j, rfl⟩
    simp only [mkW, hex, ↓reduceDIte]; rw [hinj (Classical.choose_spec hex)]
  have hmkW_notMem : ∀ {t : ℕ} (ht : t ≤ k) {φ : Fin t → V} {x : V},
      x ∉ univ.image φ → mkW t ht φ x = 4 := by
    intro t ht φ x hx
    have hnot : ¬ ∃ j : Fin t, φ j = x := fun ⟨j, hj⟩ => hx (hj ▸ mem_image_of_mem φ (mem_univ j))
    simp only [mkW, hnot, ↓reduceDIte]
  have hmkW_le : ∀ {t : ℕ} (ht : t ≤ k) (φ : Fin t → V) (x : V), mkW t ht φ x ≤ 4 :=
    fun _ _ _ => by simp only [mkW]; split_ifs <;> omega
  have hsubmod : ∀ (S : Finset V) (w : V → ℤ) (X Y : Finset V),
      (((closedNhd G (X ∪ Y) \ S).card : ℤ) - ∑ x ∈ X ∪ Y, w x) +
      (((closedNhd G (X ∩ Y) \ S).card : ℤ) - ∑ x ∈ X ∩ Y, w x) ≤
      (((closedNhd G X \ S).card : ℤ) - ∑ x ∈ X, w x) +
      (((closedNhd G Y \ S).card : ℤ) - ∑ x ∈ Y, w x) := fun S w X Y => by
    have h1 : closedNhd G (X ∪ Y) \ S = (closedNhd G X \ S) ∪ (closedNhd G Y \ S) := by
      rw [closedNhd_union, union_sdiff_distrib]
    have h2 : closedNhd G (X ∩ Y) \ S ⊆ (closedNhd G X \ S) ∩ (closedNhd G Y \ S) := fun v hv => by
      rcases mem_sdiff.mp hv with ⟨hxy, hns⟩
      have hi : v ∈ closedNhd G X ∧ v ∈ closedNhd G Y :=
        ⟨closedNhd_mono G inter_subset_left hxy, closedNhd_mono G inter_subset_right hxy⟩
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hi.1, hns⟩, mem_sdiff.mpr ⟨hi.2, hns⟩⟩
    have hn : (closedNhd G (X ∪ Y) \ S).card + (closedNhd G (X ∩ Y) \ S).card ≤
        (closedNhd G X \ S).card + (closedNhd G Y \ S).card := by
      rw [h1]; have := card_union_add_card_inter (closedNhd G X \ S) (closedNhd G Y \ S)
      have := card_le_card h2; omega
    have hi : ((closedNhd G (X ∪ Y) \ S).card : ℤ) + ((closedNhd G (X ∩ Y) \ S).card : ℤ) ≤
        ((closedNhd G X \ S).card : ℤ) + ((closedNhd G Y \ S).card : ℤ) := by exact_mod_cast hn
    have hs : (∑ x ∈ X ∪ Y, w x) + (∑ x ∈ X ∩ Y, w x) = (∑ x ∈ X, w x) + (∑ x ∈ Y, w x) :=
      sum_union_inter
    linarith
  have hpos_big : ∀ (S : Finset V) (w : V → ℤ), S.card ≤ m → (∀ x, w x ≤ 4) →
      ∀ Z : Finset V, m < Z.card → Z.card ≤ 2 * m →
        0 < ((closedNhd G Z \ S).card : ℤ) - ∑ x ∈ Z, w x := fun S w hSm hw Z hZm hZ2m => by
    have h5Z := hexp Z (by omega) hZ2m
    have hsdiff := card_le_card_sdiff_add_card (s := closedNhd G Z) (t := S)
    have hsum : ∑ x ∈ Z, w x ≤ 4 * (Z.card : ℤ) :=
      (sum_le_sum fun x _ => hw x).trans (by rw [sum_const, nsmul_eq_mul, mul_comm])
    omega
  suffices ∀ t (ht : t ≤ k), ∃ φ : Fin t → V, Function.Injective φ ∧
      (∀ i j : Fin t, par (i.castLE ht) = some (j.castLE ht) → G.Adj (φ i) (φ j)) ∧
      (∀ X : Finset V, X.card ≤ m →
        0 ≤ ((closedNhd G X \ univ.image φ).card : ℤ) - ∑ x ∈ X, mkW t ht φ x) by
    rcases this k le_rfl with ⟨φ, hinj, hadj, -⟩; exact ⟨φ, hinj, hadj⟩
  intro t; induction t with
  | zero =>
    intro ht; refine ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun X hXm => ?_⟩
    have himg : univ.image (Fin.elim0 : Fin 0 → V) = ∅ := by ext; simp
    rw [himg, sdiff_empty, sum_congr rfl fun x _ =>
      hmkW_notMem ht (by rw [himg]; exact notMem_empty x), sum_const, nsmul_eq_mul, mul_comm]
    by_cases hX0 : X.card = 0
    · simp [hX0]
    · have := hexp X (by omega) (by omega); omega
  | succ t ih =>
    intro ht1
    have ht : t ≤ k := Nat.le_of_succ_le ht1
    rcases ih ht with ⟨φ, hinj, hadj, hinv⟩
    let S : Finset V := univ.image φ
    let w : V → ℤ := mkW t ht φ
    let f : Finset V → ℤ := fun X => ((closedNhd G X \ S).card : ℤ) - ∑ x ∈ X, w x
    have hSm : S.card ≤ m := card_image_le.trans (by simp; omega)
    have hmax_tight : ∀ (P : Finset V → Prop) [DecidablePred P], P ∅ →
        (∀ A B, P A → P B → P (A ∪ B)) →
        ∃ Xstar : Finset V, Xstar.card ≤ m ∧ f Xstar = 0 ∧ P Xstar ∧
          ∀ X : Finset V, X.card ≤ m → f X = 0 → P X → X ⊆ Xstar := by
      intro P _ hP0 hPu
      let T : Finset (Finset V) := univ.filter fun X => X.card ≤ m ∧ f X = 0 ∧ P X
      have hT0 : ∅ ∈ T := by
        refine mem_filter.mpr ⟨mem_univ _, Nat.zero_le _, ?_, hP0⟩
        simp [f, closedNhd]
      obtain ⟨Xstar, hXm, hXmax⟩ := exists_max_image T Finset.card ⟨∅, hT0⟩
      rcases (mem_filter.mp hXm).2 with ⟨hXsm, hXs0, hXsP⟩
      refine ⟨Xstar, hXsm, hXs0, hXsP, fun X hXm' hX0 hXP => ?_⟩
      have hAB2m : (X ∪ Xstar).card ≤ 2 * m := (card_union_le X Xstar).trans (by omega)
      have hfi : 0 ≤ f (X ∩ Xstar) := hinv _ ((card_le_card inter_subset_left).trans hXm')
      have hfu_le : f (X ∪ Xstar) ≤ 0 := by
        have := hsubmod S w X Xstar; dsimp only [f] at *; linarith
      have hABm : (X ∪ Xstar).card ≤ m := by
        by_contra hgt; push Not at hgt
        have := hpos_big S w hSm (hmkW_le ht φ) (X ∪ Xstar) hgt hAB2m
        dsimp only [f] at hfu_le; linarith
      have hEq : Xstar = X ∪ Xstar := eq_of_subset_of_card_le subset_union_right
        (hXmax _ (mem_filter.mpr ⟨mem_univ _, hABm,
          le_antisymm hfu_le (hinv _ hABm), hPu _ _ hXP hXsP⟩))
      exact hEq.symm ▸ subset_union_left
    -- Choose the image `y` of vertex `t`, together with the optional parent vertex `parentOpt`.
    let parentOpt : Option V := (par ⟨t, ht1⟩).attach.map fun ⟨p, hp⟩ =>
      φ ⟨p.val, hord ⟨t, ht1⟩ p hp⟩
    let P : Finset V → Prop := fun X => ∀ x₀ ∈ parentOpt, x₀ ∉ X
    have hstep_y : ∃ (y : V) (Xstar : Finset V), y ∉ S ∧ y ∉ closedNhd G Xstar ∧
        (∀ X, X.card ≤ m → f X = 0 → P X → X ⊆ Xstar) ∧
        (∀ (p : Fin k) (hp : par ⟨t, ht1⟩ = some p), G.Adj (φ ⟨p.val, hord ⟨t, ht1⟩ p hp⟩) y) := by
      obtain ⟨Xstar, hXsm, hXs0, hXsP, hsub⟩ := hmax_tight P (fun _ _ => notMem_empty _)
        (fun _ _ ha hb x hx h => (mem_union.mp h).elim (ha x hx) (hb x hx))
      rcases Option.eq_none_or_eq_some (par ⟨t, ht1⟩) with hpar | ⟨p, hpar⟩
      · have hlt : (S ∪ closedNhd G Xstar).card < (univ : Finset V).card := by
          have := card_closedNhd_le G hdeg Xstar; have := card_union_le S (closedNhd G Xstar)
          rw [card_univ]; omega
        obtain ⟨y, hy⟩ : ((univ : Finset V) \ (S ∪ closedNhd G Xstar)).Nonempty := by
          rw [← card_pos, card_sdiff, inter_univ]; omega
        exact ⟨y, Xstar, fun h => (mem_sdiff.mp hy).2 (mem_union_left _ h),
          fun h => (mem_sdiff.mp hy).2 (mem_union_right _ h), hsub, fun p hp => by cases hpar ▸ hp⟩
      · let j₀ : Fin t := ⟨p.val, hord ⟨t, ht1⟩ p hpar⟩
        let x₀ : V := φ j₀
        have hx₀_opt : x₀ ∈ parentOpt := by
          rw [Option.mem_def]; dsimp only [parentOpt]; rw [Option.map_eq_some_iff]
          exact ⟨⟨p, hpar⟩, by simp [hpar], rfl⟩
        have hXsn : x₀ ∉ Xstar := hXsP x₀ hx₀_opt
        have hdeg_j₀ : forestDeg par t ht j₀ ≤ 2 := by
          have h1 := forestDeg_le_three par hchild ht1 j₀.castSucc
          have h2 := forestDeg_castSucc par ht1 j₀
          simp only [hpar, show p = j₀.castLE ht from Fin.ext rfl, ↓reduceIte] at h2; omega
        have hwx₀ : 1 ≤ w x₀ := by simp only [w, x₀, hmkW_apply ht hinj j₀]; omega
        let Z := insert x₀ Xstar
        have hZ_nn : 0 ≤ f Z := by
          have hZc : Z.card = Xstar.card + 1 := card_insert_of_notMem hXsn
          by_cases hZm : Z.card ≤ m
          · exact hinv Z hZm
          · exact le_of_lt (hpos_big S w hSm (hmkW_le ht φ) Z (by omega) (by omega))
        have hcand : 0 < (closedNhd G {x₀} \ (S ∪ closedNhd G Xstar)).card := by
          have hZu : closedNhd G Z \ S =
              (closedNhd G {x₀} \ (S ∪ closedNhd G Xstar)) ∪ (closedNhd G Xstar \ S) := by
            rw [show Z = {x₀} ∪ Xstar by ext; simp [Z], closedNhd_union]
            ext v; simp only [mem_sdiff, mem_union]; tauto
          have hZd : Disjoint (closedNhd G {x₀} \ (S ∪ closedNhd G Xstar))
              (closedNhd G Xstar \ S) :=
            disjoint_left.mpr fun _ h1 h2 =>
              (mem_sdiff.mp h1).2 (mem_union_right _ (mem_sdiff.mp h2).1)
          have hcardZ : (closedNhd G Z \ S).card =
              (closedNhd G {x₀} \ (S ∪ closedNhd G Xstar)).card + (closedNhd G Xstar \ S).card := by
            rw [hZu, card_union_of_disjoint hZd]
          have hsumZ : ∑ x ∈ Z, w x = w x₀ + ∑ x ∈ Xstar, w x := sum_insert hXsn
          dsimp only [f] at hZ_nn hXs0; rw [hcardZ, hsumZ] at hZ_nn; omega
        obtain ⟨y, hy⟩ := card_pos.mp hcand
        have hy_notS : y ∉ S := fun h => (mem_sdiff.mp hy).2 (mem_union_left _ h)
        have hy_adj : G.Adj x₀ y := by
          rcases mem_closedNhd_iff.mp (mem_sdiff.mp hy).1 with hyx | ⟨u, hu, ha⟩
          · rw [mem_singleton] at hyx
            exact absurd (hyx ▸ mem_image_of_mem φ (mem_univ j₀)) hy_notS
          · rw [mem_singleton] at hu; exact hu ▸ ha
        refine ⟨y, Xstar, hy_notS, fun h => (mem_sdiff.mp hy).2 (mem_union_right _ h), hsub,
          fun p' hp' => ?_⟩
        rcases Option.some.inj (hpar.symm.trans hp') with rfl; exact hy_adj
    obtain ⟨y, Xstar, hy_notS, hy_notN, hsub_Xstar, hy_adj⟩ := hstep_y
    let φ' : Fin (t + 1) → V := Fin.snoc φ y
    obtain ⟨hinj', hS'⟩ := snoc_inj_and_img hinj hy_notS
    let dec : V → ℤ := fun x => if x ∈ parentOpt then 1 else 0
    have hw'_le : ∀ x : V, mkW (t + 1) ht1 φ' x ≤ w x - dec x := fun x => by
      by_cases hxS : x ∈ S
      · rcases mem_image.mp hxS with ⟨j, _, rfl⟩
        have h1 : φ' j.castSucc = φ j := by simp [φ']
        dsimp only [w]
        rw [← h1, hmkW_apply ht1 hinj', h1, hmkW_apply ht hinj, forestDeg_castSucc par ht1 j]
        cases hpar : par ⟨t, ht1⟩ with
        | none => simp [dec, parentOpt, hpar]
        | some p =>
          have hopt_eq : parentOpt = some (φ ⟨p.val, hord ⟨t, ht1⟩ p hpar⟩) := by
            dsimp only [parentOpt]; rw [Option.map_eq_some_iff]
            exact ⟨⟨p, hpar⟩, by simp [hpar], rfl⟩
          have hmem_iff : φ j ∈ parentOpt ↔ j.castLE ht = p := by
            rw [Option.mem_def, hopt_eq, Option.some.injEq, hinj.eq_iff, Fin.ext_iff,
              Fin.ext_iff, Fin.val_castLE]
            exact eq_comm
          dsimp only [dec]
          by_cases hjp : j.castLE ht = p
          · rw [ite_eq_left_iff.mpr (fun h => absurd (hmem_iff.mpr hjp) h),
              ite_eq_left_iff.mpr (fun h => absurd (congrArg some hjp.symm) h)]
            push_cast; omega
          · rw [ite_eq_right_iff.mpr (fun h => absurd (hmem_iff.mp h) hjp),
              ite_eq_right_iff.mpr (fun h => absurd (Option.some.inj h).symm hjp)]
            push_cast; omega
      · have hx_notOpt : x ∉ parentOpt := by
          intro hx
          rw [Option.mem_def] at hx
          cases hpar : par ⟨t, ht1⟩ with
          | none =>
            have hnone : parentOpt = none := by simp [parentOpt, hpar]
            rw [hnone] at hx; cases hx
          | some p =>
            have hopt_eq : parentOpt = some (φ ⟨p.val, hord ⟨t, ht1⟩ p hpar⟩) := by
              dsimp only [parentOpt]; rw [Option.map_eq_some_iff]
              exact ⟨⟨p, hpar⟩, by simp [hpar], rfl⟩
            rw [hopt_eq, Option.some.injEq] at hx
            exact hxS (hx ▸ mem_image_of_mem φ (mem_univ _))
        simp only [dec, hx_notOpt, ↓reduceIte, sub_zero]
        by_cases hxy : x = y
        · subst hxy
          have h1 : φ' (Fin.last t) = x := by simp [φ']
          dsimp only [w]
          rw [← h1, hmkW_apply ht1 hinj', forestDeg_last par hord ht1, h1, hmkW_notMem ht hy_notS]
          split_ifs <;> omega
        · dsimp only [w]
          rw [hmkW_notMem ht1 (by rw [hS']; simp [S, hxS, hxy]), hmkW_notMem ht hxS]
    refine ⟨φ', hinj', fun a b => ?_, fun X hXm => ?_⟩
    · refine Fin.lastCases ?_ (fun a' => ?_) a
      · refine Fin.lastCases ?_ (fun b' => ?_) b
        · intro hab; exact absurd (hord _ _ hab) (lt_irrefl _)
        · intro hab
          have hpar : par ⟨t, ht1⟩ = some (b'.castLE ht) := hab
          have h1 : φ' (Fin.last t) = y := by simp [φ']
          have h2 : φ' b'.castSucc = φ b' := by simp [φ']
          rw [h1, h2]; exact (hy_adj (b'.castLE ht) hpar).symm
      · refine Fin.lastCases ?_ (fun b' => ?_) b
        · intro hab
          have : t < a'.val := hord (a'.castSucc.castLE ht1) ((Fin.last t).castLE ht1) hab; omega
        · intro hab
          rw [show φ' a'.castSucc = φ a' by simp [φ'],
            show φ' b'.castSucc = φ b' by simp [φ']]
          exact hadj a' b' hab
    · rw [hS']
      have hsum_le : ∑ x ∈ X, mkW (t + 1) ht1 φ' x ≤ (∑ x ∈ X, w x) - ∑ x ∈ X, dec x := by
        rw [← sum_sub_distrib]; exact sum_le_sum fun x _ => hw'_le x
      have hdec_nn : 0 ≤ ∑ x ∈ X, dec x :=
        sum_nonneg fun x _ => by dsimp only [dec]; split_ifs <;> omega
      by_cases hyX : y ∈ closedNhd G X
      · have hcs : ((closedNhd G X \ insert y S).card : ℤ) + 1 =
            ((closedNhd G X \ S).card : ℤ) := by
          have hEq : closedNhd G X \ insert y S = (closedNhd G X \ S).erase y := by
            ext z; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; tauto
          exact_mod_cast (by rw [hEq]; exact card_erase_add_one (mem_sdiff.mpr ⟨hyX, hy_notS⟩))
        dsimp only [S] at hcs
        have hf0 : 0 ≤ f X := hinv X hXm
        by_cases hPX : P X
        · have hX_nt : f X ≠ 0 := fun h0 => hy_notN (closedNhd_mono G (hsub_Xstar X hXm h0 hPX) hyX)
          dsimp only [f, S] at hf0 hX_nt; omega
        · dsimp only [P] at hPX; push Not at hPX
          rcases hPX with ⟨x₀, hx₀opt, hx₀X⟩
          have hdec1 : 1 ≤ ∑ x ∈ X, dec x :=
            (show (1 : ℤ) = dec x₀ by simp only [dec, hx₀opt, ↓reduceIte]).trans_le
              (single_le_sum (fun x _ => by dsimp only [dec]; split_ifs <;> omega) hx₀X)
          dsimp only [f, S] at hf0; omega
      · have hEq : closedNhd G X \ insert y (univ.image φ) = closedNhd G X \ (univ.image φ) := by
          ext z; simp only [mem_sdiff, mem_insert, not_or]
          exact ⟨fun ⟨hz, _, hn⟩ => ⟨hz, hn⟩, fun ⟨hz, hn⟩ => ⟨hz, fun h => hyX (h ▸ hz), hn⟩⟩
        rw [hEq]; have hf0 : 0 ≤ f X := hinv X hXm; dsimp only [f, S] at hf0; omega

/-! ### Part 3: Binarization of `1`-Degenerate Bounded-Degree Hypergraphs -/

/-- `ParentChain par s a b` means `b` is reachable from `a` in at most `s` parent steps. -/
private def ParentChain {k : ℕ} (par : Fin k → Option (Fin k)) : ℕ → Fin k → Fin k → Prop
  | 0, a, b => a = b
  | s + 1, a, b => ParentChain par s a b ∨ ∃ c, par a = some c ∧ ParentChain par s c b

private lemma parentChain_refl {k : ℕ} (par : Fin k → Option (Fin k)) (s : ℕ) (a : Fin k) :
    ParentChain par s a a := by
  induction s with | zero => rfl | succ _ ih => exact Or.inl ih

/-- Lexicographic bijection `(Σ v : Fin n, Fin (sz v)) ≃ Fin (∑ v, sz v)` via prefix sums. -/
private lemma exists_sigmaFin_equiv {n : ℕ} (sz : Fin n → ℕ) :
    ∃ e : (Σ v : Fin n, Fin (sz v)) ≃ Fin (∑ v, sz v),
      ∀ a b : Σ v : Fin n, Fin (sz v),
        (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.val < b.2.val)) → e a < e b := by
  let off (v : Fin n) : ℕ := ∑ u ∈ univ.filter (· < v), sz u
  have hoff_step : ∀ {v₁ v₂ : Fin n}, v₁ < v₂ → off v₁ + sz v₁ ≤ off v₂ := fun {v₁ v₂} hlt => by
    have hsub : insert v₁ (univ.filter (· < v₁)) ⊆ univ.filter (· < v₂) := fun u hu => by
      rcases mem_insert.mp hu with rfl | hu1
      · exact mem_filter.mpr ⟨mem_univ _, hlt⟩
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu1).2.trans hlt⟩
    have := sum_le_sum_of_subset (f := sz) hsub; rw [sum_insert (by simp)] at this
    dsimp only [off]; omega
  have hoff_bound : ∀ v : Fin n, off v + sz v ≤ ∑ u, sz u := fun v => by
    have := sum_le_sum_of_subset (f := sz) (subset_univ (insert v (univ.filter (· < v))))
    rw [sum_insert (by simp)] at this; dsimp only [off]; omega
  let toIdx : (Σ v : Fin n, Fin (sz v)) → Fin (∑ u, sz u) :=
    fun ⟨v, j⟩ => ⟨off v + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (hoff_bound v)⟩
  have hlt : ∀ a b : Σ v : Fin n, Fin (sz v),
      (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.val < b.2.val)) → toIdx a < toIdx b := by
    rintro ⟨v₁, j₁⟩ ⟨v₂, j₂⟩ (h1 | ⟨rfl, h2⟩)
    · exact Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left j₁.isLt _)
        ((hoff_step h1).trans (Nat.le_add_right _ _)))
    · exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h2 _)
  have hinj : Function.Injective toIdx := by
    rintro ⟨v₁, j₁⟩ ⟨v₂, j₂⟩ hEq
    have hval : off v₁ + j₁.val = off v₂ + j₂.val := congrArg Fin.val hEq
    rcases lt_trichotomy v₁ v₂ with h1 | rfl | h1
    · have := hoff_step h1; have := j₁.isLt; omega
    · exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hval)))
    · have := hoff_step h1; have := j₂.isLt; omega
  have hcard : Fintype.card (Σ v : Fin n, Fin (sz v)) = Fintype.card (Fin (∑ u, sz u)) := by
    simp [Fintype.card_sigma]
  exact ⟨Equiv.ofBijective toIdx
    ((Fintype.bijective_iff_injective_and_card toIdx).mpr ⟨hinj, hcard⟩), hlt⟩

/-- Binarize a rooted-order forest on `Fin n` with max out-degree `≤ 2 ^ d` into a rooted-order
binary forest on `k ≤ 3 * n` vertices with parent-child distances `≤ d + 1`. -/
private theorem binarize_forest {n d : ℕ} (fpar : Fin n → Option (Fin n))
    (hord : ∀ i j, fpar i = some j → j < i)
    (hdeg : ∀ j : Fin n, (univ.filter fun i => fpar i = some j).card ≤ 2 ^ d) :
    ∃ (k : ℕ) (bpar : Fin k → Option (Fin k)) (embed : Fin n → Fin k),
      k ≤ 3 * n ∧
      (∀ a b, bpar a = some b → b < a) ∧
      (∀ b : Fin k, (univ.filter fun a => bpar a = some b).card ≤ 2) ∧
      Function.Injective embed ∧
      ∀ i j, fpar i = some j → ParentChain bpar (d + 1) (embed i) (embed j) := by
  classical
  let ch (v : Fin n) : Finset (Fin n) := univ.filter fun w => fpar w = some v
  let c (v : Fin n) : ℕ := (ch v).card
  let sz (v : Fin n) : ℕ := max 1 (2 * c v - 1)
  have hsz_pos : ∀ v, 1 ≤ sz v := fun v => le_max_left _ _
  have hsum_c : ∑ v : Fin n, c v ≤ n := by
    have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin n)) : Set (Fin n)) ch :=
      fun _ _ _ _ huv => disjoint_left.mpr fun _ hwu hwv =>
        huv (Option.some.inj ((mem_filter.mp hwu).2.symm.trans (mem_filter.mp hwv).2))
    calc ∑ v : Fin n, c v = (univ.biUnion ch).card := (card_biUnion hdisj).symm
      _ ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
      _ = n := by simp
  set k : ℕ := ∑ v : Fin n, sz v
  have hk_le : k ≤ 3 * n := by
    calc k ≤ ∑ v : Fin n, (2 * c v + 1) := sum_le_sum fun v _ => by dsimp only [sz]; omega
      _ = 2 * (∑ v : Fin n, c v) + n := by
          rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one]
      _ ≤ 3 * n := by omega
  obtain ⟨eIdx, heIdx_lt⟩ := exists_sigmaFin_equiv sz
  let B := Σ v : Fin n, Fin (sz v)
  let rank (v : Fin n) : {w // w ∈ ch v} ≃ Fin (c v) := (ch v).equivFin
  let bparB : B → Option B := fun ⟨v, j⟩ =>
    if hj : 0 < j.val then some ⟨v, ⟨(j.val + 1) / 2 - 1, by omega⟩⟩
    else match hf : fpar v with
      | none => none
      | some u =>
        have hv_ch : v ∈ ch u := mem_filter.mpr ⟨mem_univ _, hf⟩
        have hcu : 1 ≤ c u := Finset.card_pos.mpr ⟨v, hv_ch⟩
        have ht : (rank u ⟨v, hv_ch⟩).val < c u := (rank u ⟨v, hv_ch⟩).isLt
        some ⟨u, ⟨c u - 1 + (rank u ⟨v, hv_ch⟩).val, by dsimp only [sz]; omega⟩⟩
  let bpar : Fin k → Option (Fin k) := fun a => (bparB (eIdx.symm a)).map eIdx
  let embed : Fin n → Fin k := fun v => eIdx ⟨v, ⟨0, hsz_pos v⟩⟩
  have hbpar_apply : ∀ a : B, bpar (eIdx a) = (bparB a).map eIdx := fun a => by
    simp [bpar]
  have hbparB_eq : ∀ (v : Fin n) (j' : Fin (sz v)) (u : Fin n) (j : Fin (sz u)),
      bparB ⟨v, j'⟩ = some ⟨u, j⟩ →
      (v = u ∧ 0 < j'.val ∧ (j'.val + 1) / 2 - 1 = j.val) ∨
      (j'.val = 0 ∧ ∃ hf : fpar v = some u,
        c u - 1 + (rank u ⟨v, mem_filter.mpr ⟨mem_univ _, hf⟩⟩).val = j.val) := by
    intro v j' u j heq; dsimp only [bparB] at heq
    split_ifs at heq with hj'
    · rcases Option.some.inj heq with hp
      have hvu : v = u := congrArg Sigma.fst hp; subst hvu
      exact Or.inl ⟨rfl, hj', congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hp).2)⟩
    · split at heq
      · cases heq
      · rename_i u' hf; rcases Option.some.inj heq with hp
        have hu' : u' = u := congrArg Sigma.fst hp; subst u'
        exact Or.inr ⟨by omega, hf, congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hp).2)⟩
  have hbpar_ord : ∀ a b, bpar a = some b → b < a := by
    intro a b hab
    simp only [bpar, Option.map_eq_some_iff] at hab
    rcases hab with ⟨⟨u, j⟩, hbB, rfl⟩
    suffices eIdx ⟨u, j⟩ < eIdx (eIdx.symm a) by simpa using this
    rcases haB : eIdx.symm a with ⟨v, j'⟩; rw [haB] at hbB
    rcases hbparB_eq v j' u j hbB with ⟨rfl, hj', hdiv⟩ | ⟨_, hf, _⟩
    · exact heIdx_lt _ _ (Or.inr ⟨rfl, by dsimp only; omega⟩)
    · exact heIdx_lt _ _ (Or.inl (hord v u hf))
  have hbpar_deg : ∀ b : Fin k, (univ.filter fun a => bpar a = some b).card ≤ 2 := by
    intro b; rcases hbB : eIdx.symm b with ⟨u, j⟩
    have hcard_eq : (univ.filter fun a => bpar a = some b).card =
        (univ.filter fun aB : B => bparB aB = some ⟨u, j⟩).card :=
      card_bij (fun a _ => eIdx.symm a)
        (fun a ha => by
          have := (mem_filter.mp ha).2; simp only [bpar, Option.map_eq_some_iff] at this
          rcases this with ⟨x, hx, hxb⟩
          have hxEq : x = ⟨u, j⟩ := by rw [← hbB, ← hxb, eIdx.symm_apply_apply]
          exact mem_filter.mpr ⟨mem_univ _, hxEq ▸ hx⟩)
        (fun _ _ _ _ h => eIdx.symm.injective h)
        (fun aB haB => ⟨eIdx aB, mem_filter.mpr ⟨mem_univ _, by
          rw [hbpar_apply, (mem_filter.mp haB).2, Option.map_some, ← hbB, eIdx.apply_symm_apply]⟩,
          eIdx.symm_apply_apply aB⟩)
    rw [hcard_eq]
    by_cases hleaf : j.val + 1 < c u
    · let S2 : Finset B :=
        (univ.filter fun j' : Fin (sz u) => j'.val = 2 * j.val + 1 ∨ j'.val = 2 * j.val + 2).image
          (fun j' => (⟨u, j'⟩ : B))
      have hsub : (univ.filter fun aB : B => bparB aB = some ⟨u, j⟩) ⊆ S2 := by
        rintro ⟨v, j'⟩ hmem
        rcases hbparB_eq v j' u j (mem_filter.mp hmem).2 with ⟨rfl, _, _⟩ | ⟨_, _, _⟩
        · exact mem_image.mpr ⟨j', mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩
        · omega
      exact ((card_le_card hsub).trans card_image_le).trans ((card_le_card_of_injOn Fin.val
        (t := {2 * j.val + 1, 2 * j.val + 2}) (fun j' hj' => by simpa using hj')
        (fun _ _ _ _ h => Fin.ext h)).trans card_le_two)
    · refine (card_le_one.mpr ?_).trans (by norm_num)
      rintro ⟨v₁, j₁⟩ h1 ⟨v₂, j₂⟩ h2
      rcases hbparB_eq v₁ j₁ u j (mem_filter.mp h1).2 with ⟨rfl, _, _⟩ | ⟨hj1, hf1, hr1⟩
      · have := j₁.isLt; dsimp only [sz] at this; omega
      rcases hbparB_eq v₂ j₂ u j (mem_filter.mp h2).2 with ⟨rfl, _, _⟩ | ⟨hj2, hf2, hr2⟩
      · have := j₂.isLt; dsimp only [sz] at this; omega
      have hv_eq : v₁ = v₂ := congrArg Subtype.val
        ((rank u).injective (Fin.ext (by omega) : rank u ⟨v₁, _⟩ = rank u ⟨v₂, _⟩))
      subst hv_eq; exact Sigma.ext rfl (heq_of_eq (Fin.ext (hj1.trans hj2.symm)))
  have hheap : ∀ (s : ℕ) (u : Fin n) (j : Fin (sz u)),
      j.val + 1 < 2 ^ (s + 1) → ParentChain bpar s (eIdx ⟨u, j⟩) (embed u) := by
    intro s; induction s with
    | zero => intro u j hj; rw [show j = ⟨0, hsz_pos u⟩ from Fin.ext (by simp at hj; omega)]; rfl
    | succ s ih =>
      intro u j hj
      by_cases hj0 : j.val = 0
      · rw [show j = ⟨0, hsz_pos u⟩ from Fin.ext hj0]; exact parentChain_refl bpar (s + 1) _
      · let j' : Fin (sz u) := ⟨(j.val + 1) / 2 - 1, by omega⟩
        refine Or.inr ⟨eIdx ⟨u, j'⟩, ?_, ih u j' ?_⟩
        · rw [hbpar_apply]; dsimp only [bparB]
          have hpos : 0 < j.val := Nat.pos_of_ne_zero hj0
          simp only [hpos, ↓reduceDIte, Option.map_some, j']
        · have h2 : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := by ring
          dsimp only [j']; omega
  refine ⟨k, bpar, embed, hk_le, hbpar_ord, hbpar_deg,
    fun _ _ h => congrArg Sigma.fst (eIdx.injective h), fun i j hf => ?_⟩
  have hi_ch : i ∈ ch j := mem_filter.mpr ⟨mem_univ _, hf⟩
  have hcj_pos : 1 ≤ c j := Finset.card_pos.mpr ⟨i, hi_ch⟩
  have hcj_le : c j ≤ 2 ^ d := hdeg j
  let leaf : Fin (sz j) := ⟨c j - 1 + (rank j ⟨i, hi_ch⟩).val, by
    have := (rank j ⟨i, hi_ch⟩).isLt; dsimp only [sz]; omega⟩
  refine Or.inr ⟨eIdx ⟨j, leaf⟩, ?_, hheap d j leaf ?_⟩
  · rw [show embed i = eIdx ⟨i, ⟨0, hsz_pos i⟩⟩ from rfl, hbpar_apply]; dsimp only [bparB]
    simp only [lt_irrefl, ↓reduceDIte]
    split
    · rename_i hnone; exact absurd (hnone.symm.trans hf) (by simp)
    · rename_i u hu
      have hju : u = j := Option.some.inj (hu.symm.trans hf)
      subst hju; rfl
  · have := (rank j ⟨i, hi_ch⟩).isLt; have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    dsimp only [leaf]; omega

/-- Extract a rooted-order forest `fpar` from a `1`-degenerate `r`-uniform hypergraph (`r ≥ 2`)
of maximum degree `≤ Δ` such that every hyperedge contains a parent-child pair. -/
private theorem extract_forest_of_one_degenerate {r n Δ : ℕ} (hr : 2 ≤ r)
    {H : TauCeti.UniformHypergraph r (Fin n)} (hH : H ∈ BoundedDegDegenerateClass r n 1 Δ) :
    ∃ (ord : Fin n ≃ Fin n) (fpar : Fin n → Option (Fin n)),
      (∀ i j, fpar i = some j → j < i) ∧
      (∀ j : Fin n, (univ.filter fun i => fpar i = some j).card ≤ Δ) ∧
      (∀ e ∈ H.edges, ∃ i j : Fin n, ord i ∈ e ∧ ord j ∈ e ∧ fpar i = some j) := by
  classical
  rcases mem_boundedDegDegenerateClass_iff.mp hH with ⟨hdeg1, hdegH⟩
  rcases isDegenerate_iff_exists_backLink_ordering_fin.mp hdeg1 with ⟨ord, hord⟩
  rw [isDegenerateOrdering_def] at hord
  have hmem_nonempty : ∀ (i : Fin n) (b : Finset (Fin n)), b ∈ backLink H ord i → b.Nonempty :=
    fun i b hb => card_pos.mp (by rw [card_of_mem_link (backLink_subset_link H ord i hb)]; omega)
  let fpar : Fin n → Option (Fin n) := fun i =>
    if h : (backLink H ord i).Nonempty then
      some (ord.symm (hmem_nonempty i h.choose h.choose_spec).choose)
    else none
  have hfpar_spec : ∀ i j, fpar i = some j → ∃ b ∈ backLink H ord i, ord j ∈ b := fun i j hij => by
    dsimp only [fpar] at hij; split_ifs at hij with h
    · refine ⟨h.choose, h.choose_spec, ?_⟩
      rw [← Option.some.inj hij, Equiv.apply_symm_apply]
      exact (hmem_nonempty i h.choose h.choose_spec).choose_spec
  refine ⟨ord, fpar, fun i j hij => ?_, fun j => ?_, fun e he => ?_⟩
  · rcases hfpar_spec i j hij with ⟨b, hb, hjb⟩
    simpa using (mem_backLink_iff.mp hb).2 (ord j) hjb
  · have hle_inc : (univ.filter fun i => fpar i = some j).card ≤ (H.incEdges (ord j)).card := by
      let edgeOf : ∀ i, fpar i = some j → Finset (Fin n) := fun i hij =>
        insert (ord i) (hfpar_spec i j hij).choose
      refine card_le_card_of_injOn (fun i => if h : fpar i = some j then edgeOf i h else ∅) ?_ ?_
      · intro i hi
        have hij : fpar i = some j := (mem_filter.mp (mem_coe.mp hi)).2
        simp only [mem_coe, hij, ↓reduceDIte, TauCeti.UniformHypergraph.mem_incEdges_iff]
        have hb := (hfpar_spec i j hij).choose_spec
        exact ⟨(mem_link_iff.mp (mem_backLink_iff.mp hb.1).1).2, mem_insert_of_mem hb.2⟩
      · intro i₁ hi₁ i₂ hi₂ hEq
        have h1 : fpar i₁ = some j := (mem_filter.mp (mem_coe.mp hi₁)).2
        have h2 : fpar i₂ = some j := (mem_filter.mp (mem_coe.mp hi₂)).2
        simp only [h1, h2, ↓reduceDIte] at hEq
        have hmax : ∀ i (hi : fpar i = some j) u, u ∈ edgeOf i hi → ord.symm u ≤ i := by
          intro i hi u hu; rcases mem_insert.mp hu with rfl | hub
          · simp
          · exact le_of_lt ((mem_backLink_iff.mp (hfpar_spec i j hi).choose_spec.1).2 u hub)
        exact le_antisymm
          (by simpa using hmax i₂ h2 (ord i₁) (hEq ▸ mem_insert_self _ _))
          (by simpa using hmax i₁ h1 (ord i₂) (hEq.symm ▸ mem_insert_self _ _))
    rw [← TauCeti.UniformHypergraph.degree_def] at hle_inc; exact hle_inc.trans (hdegH (ord j))
  · have he_ne : e.Nonempty := card_pos.mp (by rw [H.edge_card e he]; omega)
    let i : Fin n := (e.image ord.symm).max' (he_ne.image ord.symm)
    have hi_mem : ord i ∈ e := by
      rcases mem_image.mp (max'_mem (e.image ord.symm) (he_ne.image ord.symm)) with ⟨v, hv, hvEq⟩
      dsimp only [i]; rw [← hvEq, Equiv.apply_symm_apply]; exact hv
    have hb_mem : e.erase (ord i) ∈ backLink H ord i :=
      mem_backLink_iff.mpr ⟨mem_link_iff.mpr ⟨notMem_erase _ _, by rwa [insert_erase hi_mem]⟩,
        fun u hu => lt_of_le_of_ne (le_max' _ _ (mem_image_of_mem ord.symm (mem_erase.mp hu).2))
          fun hEq => (mem_erase.mp hu).1 (by simpa using congrArg ord hEq)⟩
    have hne_bl : (backLink H ord i).Nonempty := ⟨e.erase (ord i), hb_mem⟩
    have huniq : hne_bl.choose = e.erase (ord i) :=
      card_le_one.mp (hord i) hne_bl.choose hne_bl.choose_spec (e.erase (ord i)) hb_mem
    let u := (hmem_nonempty i hne_bl.choose hne_bl.choose_spec).choose
    have hu_er : u ∈ e.erase (ord i) :=
      huniq ▸ (hmem_nonempty i hne_bl.choose hne_bl.choose_spec).choose_spec
    exact ⟨i, ord.symm u, hi_mem, by rw [Equiv.apply_symm_apply]; exact (mem_erase.mp hu_er).2,
      by simp only [fpar, hne_bl, ↓reduceDIte, u]⟩

/-! ### Part 4: Power-Graph Lifting and Disproof of Literal Theorem 1.2 -/

/-- `ReachableIn G L u v` holds if `v` is reachable from `u` in at most `L` steps of `G`. -/
private def ReachableIn {V : Type*} (G : SimpleGraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | L + 1, u, v => ReachableIn G L u v ∨ ∃ w, ReachableIn G L u w ∧ G.Adj w v

private lemma reachableIn_add {V : Type*} {G : SimpleGraph V} {L₁ L₂ : ℕ} {u v w : V}
    (h1 : ReachableIn G L₁ u v) (h2 : ReachableIn G L₂ v w) : ReachableIn G (L₁ + L₂) u w := by
  induction L₂ generalizing w with
  | zero => exact h2 ▸ h1
  | succ _ ih => rcases h2 with h2 | ⟨z, hz, ha⟩; exacts [Or.inl (ih h2), Or.inr ⟨z, ih hz, ha⟩]

private lemma parentChain_to_reachableIn {k : ℕ} {V : Type*} {par : Fin k → Option (Fin k)}
    {G : SimpleGraph V} {φ : Fin k → V} (hadj : ∀ a b, par a = some b → G.Adj (φ a) (φ b))
    {s : ℕ} {a b : Fin k} (h : ParentChain par s a b) : ReachableIn G s (φ a) (φ b) := by
  induction s generalizing a with
  | zero => exact congrArg φ h
  | succ s ih =>
    rcases h with h | ⟨c, hpc, hcb⟩
    · exact Or.inl (ih h)
    · have h1 : ReachableIn G 1 (φ a) (φ c) := Or.inr ⟨φ a, rfl, hadj a c hpc⟩
      simpa [add_comm] using reachableIn_add h1 (ih hcb)

/-- The ball of radius `L` around `u` in `G`. -/
private def graphBall {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → V → Finset V
  | 0, u => {u}
  | L + 1, u => graphBall G L u ∪ (graphBall G L u).biUnion fun w => G.neighborFinset w

private lemma mem_graphBall_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (u v : V) :
    v ∈ graphBall G L u ↔ ReachableIn G L u v := by
  induction L generalizing v with
  | zero => simp [graphBall, ReachableIn, eq_comm]
  | succ _ ih =>
    simp only [graphBall, ReachableIn, mem_union, mem_biUnion, SimpleGraph.mem_neighborFinset, ih]

private lemma card_graphBall_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hdeg : ∀ u : V, (G.neighborFinset u).card ≤ Δ) (L : ℕ) (u : V) :
    (graphBall G L u).card ≤ (Δ + 1) ^ L := by
  induction L with
  | zero => simp [graphBall]
  | succ L ih =>
    calc (graphBall G (L + 1) u).card
        ≤ (graphBall G L u).card + ∑ w ∈ graphBall G L u, (G.neighborFinset w).card :=
          (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
      _ ≤ (graphBall G L u).card + ∑ _w ∈ graphBall G L u, Δ :=
          Nat.add_le_add_left (sum_le_sum fun w _ => hdeg w) _
      _ = (Δ + 1) * (graphBall G L u).card := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ (Δ + 1) * (Δ + 1) ^ L := Nat.mul_le_mul_left _ ih
      _ = (Δ + 1) ^ (L + 1) := by ring

/-- General sparse universal hypergraph for `BoundedDegDegenerateClass r n 1 (r + 1)`
when `r ≥ 2`, `n ≥ 1`, and `r + 1 ≤ 2 ^ d`. -/
private theorem exists_sparse_universal {r n d : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (hd : r + 1 ≤ 2 ^ d) :
    ∃ Γ : TauCeti.UniformHypergraph r (Fin (120 * n)),
      IsUniversalFor (BoundedDegDegenerateClass r n 1 (r + 1)) Γ ∧
      Γ.edges.card ≤ 31 ^ (d + 1) * (120 * n) * (120 * n).choose (r - 2) := by
  classical
  obtain ⟨π, hdeg, hexp⟩ := exists_permutation_expander
    (m := 3 * n) (N := 120 * n) (by omega) (by ring)
  let G₀ := permGraph π
  let L := d + 1
  let Γ : TauCeti.UniformHypergraph r (Fin (120 * n)) :=
    ⟨(univ.powersetCard r).filter fun e => ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ ReachableIn G₀ L u v,
      fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2⟩
  refine ⟨Γ, ?_, ?_⟩
  · rw [isUniversalFor_def]; intro H hH
    obtain ⟨ord, fpar, hfpar_ord, hfpar_deg, hfpar_edge⟩ := extract_forest_of_one_degenerate hr hH
    obtain ⟨k, bpar, embed, hk_le, hbpar_ord, hbpar_deg, hembed_inj, hchain⟩ :=
      binarize_forest fpar hfpar_ord (fun j => (hfpar_deg j).trans hd)
    obtain ⟨φ, hφ_inj, hφ_adj⟩ := friedman_pippenger_embed G₀ hdeg
      (by rw [Fintype.card_fin]; omega) hexp hk_le bpar hbpar_ord hbpar_deg
    let ψ : Fin n → Fin (120 * n) := fun x => φ (embed (ord.symm x))
    have hψ_inj : Function.Injective ψ := hφ_inj.comp (hembed_inj.comp ord.symm.injective)
    refine TauCeti.UniformHypergraph.embeds_iff.mpr
      ⟨ψ, TauCeti.UniformHypergraph.isEmbed_iff.mpr
        ⟨hψ_inj, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he => ?_⟩⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_image_of_injective e hψ_inj, H.edge_card e he]⟩, ?_⟩
    rcases hfpar_edge e he with ⟨i, j, hi, hj, hij⟩
    exact ⟨ψ (ord i), mem_image_of_mem ψ hi, ψ (ord j), mem_image_of_mem ψ hj,
      fun hEq => (ne_of_gt (hfpar_ord i j hij)) (ord.injective (hψ_inj hEq)),
      by simpa [ψ] using parentChain_to_reachableIn hφ_adj (hchain i j hij)⟩
  · have hcover : Γ.edges ⊆ (univ : Finset (Fin (120 * n))).biUnion fun u =>
        (graphBall G₀ L u).biUnion fun v =>
          ((univ : Finset (Fin (120 * n))).powersetCard (r - 2)).image
            fun s => insert u (insert v s) := by
      intro e he
      rcases mem_filter.mp he with ⟨he_card, u, hu, v, hv, huv, hreach⟩
      have hcard : e.card = r := (mem_powersetCard.mp he_card).2
      have hv_er : v ∈ e.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
      have hs_card : ((e.erase u).erase v).card = r - 2 := by
        rw [card_erase_of_mem hv_er, card_erase_of_mem hu, hcard]; omega
      exact mem_biUnion.mpr ⟨u, mem_univ _, mem_biUnion.mpr ⟨v,
        (mem_graphBall_iff G₀ L u v).mpr hreach,
        mem_image.mpr ⟨(e.erase u).erase v, mem_powersetCard.mpr ⟨subset_univ _, hs_card⟩,
          by rw [insert_erase hv_er, insert_erase hu]⟩⟩⟩
    calc Γ.edges.card
        ≤ ∑ u : Fin (120 * n), ∑ _v ∈ graphBall G₀ L u, (120 * n).choose (r - 2) :=
          (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum fun _ _ =>
            card_biUnion_le.trans (sum_le_sum fun _ _ =>
              card_image_le.trans (by simp [card_powersetCard]))))
      _ = ∑ u : Fin (120 * n), (graphBall G₀ L u).card * (120 * n).choose (r - 2) :=
          sum_congr rfl fun _ _ => by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ _u : Fin (120 * n), 31 ^ L * (120 * n).choose (r - 2) :=
          sum_le_sum fun u _ => Nat.mul_le_mul_right _ (card_graphBall_le G₀ hdeg L u)
      _ = 31 ^ L * (120 * n) * (120 * n).choose (r - 2) := by
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- Quantitative disproof of literal Theorem 1.2 (`thm:lower_bd`, `main.tex:122-124`) at
`r = 500`, `D = 1` for every `n ≥ 500`. -/
theorem thm_lower_bd_counterexample_at_500 {n : ℕ} (hn : 500 ≤ n) :
    ∃ Γ : TauCeti.UniformHypergraph 500 (Fin (120 * n)),
      IsUniversalFor (BoundedDegDegenerateClass 500 n 1 (500 * 1 + 1)) Γ ∧
      (Γ.edges.card : ℝ) <
        (1 / (100 * (500 : ℝ) ^ 2 * (1 : ℝ))) * (n : ℝ) ^ ((500 : ℝ) - 1 / (1 : ℝ)) := by
  obtain ⟨Γ, huniv, hedge⟩ :=
    exists_sparse_universal (r := 500) (n := n) (d := 9) (by norm_num) (by omega) (by norm_num)
  refine ⟨Γ, huniv, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show ((500 : ℝ) - 1 / (1 : ℝ)) = ((499 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h34 : (360 : ℝ) / 498 ≤ 3 / 4 := by norm_num
  have hch2 : ((120 * n).choose 498 : ℝ) ≤ ((3 : ℝ) / 4) ^ 498 * (n : ℝ) ^ 498 := by
    calc ((120 * n).choose 498 : ℝ)
        ≤ (Real.exp 1 * ((120 * n : ℕ) : ℝ) / 498) ^ 498 :=
          choose_upper_bound (n := 120 * n) (k := 498) (by norm_num)
      _ ≤ (3 * (120 * (n : ℝ)) / 498) ^ 498 := by push_cast; gcongr
      _ = ((360 : ℝ) / 498 * (n : ℝ)) ^ 498 := by congr 1; ring
      _ ≤ ((3 : ℝ) / 4 * (n : ℝ)) ^ 498 := by gcongr
      _ = ((3 : ℝ) / 4) ^ 498 * (n : ℝ) ^ 498 := mul_pow _ _ _
  have hconst : (31 : ℝ) ^ 10 * 120 * ((3 : ℝ) / 4) ^ 498 <
      1 / (100 * (500 : ℝ) ^ 2 * (1 : ℝ)) := by
    have hpow : ((3 : ℝ) / 4) ^ 498 ≤ (1 / 3 : ℝ) ^ 53 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 212 ≤ 498 by norm_num)).trans
        (by rw [show (212 : ℕ) = 4 * 53 by norm_num, pow_mul]
            exact pow_le_pow_left₀ (by norm_num) (by norm_num) 53)
    exact (by gcongr : (31 : ℝ) ^ 10 * 120 * ((3 : ℝ) / 4) ^ 498 ≤
      (31 : ℝ) ^ 10 * 120 * (1 / 3 : ℝ) ^ 53).trans_lt (by norm_num)
  have hedge_r : (Γ.edges.card : ℝ) ≤
      (31 : ℝ) ^ 10 * (120 * (n : ℝ)) * ((120 * n).choose 498 : ℝ) := by
    have h : (Γ.edges.card : ℝ) ≤ ((31 ^ 10 * (120 * n) * (120 * n).choose 498 : ℕ) : ℝ) := by
      exact_mod_cast hedge
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have hrearr : (31 : ℝ) ^ 10 * (120 * (n : ℝ)) * (((3 : ℝ) / 4) ^ 498 * (n : ℝ) ^ 498) =
      ((31 : ℝ) ^ 10 * 120 * ((3 : ℝ) / 4) ^ 498) * (n : ℝ) ^ 499 := by
    have hpow : (n : ℝ) ^ 499 = (n : ℝ) * (n : ℝ) ^ 498 := by
      rw [show (499 : ℕ) = 498 + 1 from rfl, pow_succ']
    rw [hpow]
    generalize ((3 : ℝ) / 4) ^ 498 = c
    generalize (n : ℝ) ^ 498 = m
    ring
  calc (Γ.edges.card : ℝ)
      ≤ (31 : ℝ) ^ 10 * (120 * (n : ℝ)) * (((3 : ℝ) / 4) ^ 498 * (n : ℝ) ^ 498) :=
        hedge_r.trans (by gcongr)
    _ = ((31 : ℝ) ^ 10 * 120 * ((3 : ℝ) / 4) ^ 498) * (n : ℝ) ^ 499 := hrearr
    _ < (1 / (100 * (500 : ℝ) ^ 2 * (1 : ℝ))) * (n : ℝ) ^ 499 :=
        mul_lt_mul_of_pos_right hconst (pow_pos hn_pos 499)

/-- Disproof of the literal statement of Theorem 1.2 (`thm:lower_bd`, `main.tex:122-124`):
for `r = 500`, `D = 1`, and arbitrarily large `n`, there exists a universal hypergraph for
`ℋ^{(r)}_{rD + 1}(n, D)` with strictly fewer than `(1 / (100 r^2 D)) * n^(r - 1 / D)` edges. -/
theorem thm_lower_bd_false :
    ∃ r D : ℕ, 2 ≤ r ∧ 1 ≤ D ∧
      ∀ n₀ : ℕ, ∃ n ≥ n₀,
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
          (Γ : TauCeti.UniformHypergraph r V),
          IsUniversalFor (BoundedDegDegenerateClass r n D (r * D + 1)) Γ ∧
          (Γ.edges.card : ℝ) <
            (1 / (100 * (r : ℝ) ^ 2 * (D : ℝ))) * (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ)) := by
  refine ⟨500, 1, by norm_num, by norm_num, fun n₀ => ?_⟩
  refine ⟨max n₀ 500, le_max_left _ _, Fin (120 * max n₀ 500), inferInstance, inferInstance, ?_⟩
  simpa [Nat.cast_ofNat] using thm_lower_bd_counterexample_at_500 (le_max_right n₀ 500)

end Papers.arxiv_2511_23341
