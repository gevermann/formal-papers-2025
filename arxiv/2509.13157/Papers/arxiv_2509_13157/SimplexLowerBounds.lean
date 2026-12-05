module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Toyos-Marfurt, Petr Kuznetsov,
   "Space-Time Trade-off in Bounded Iterated Memory", arXiv:2509.13157,
   https://arxiv.org/abs/2509.13157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2509_13157.NecessaryCondition

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simplex Protocols and Lower-Bound Refutations (Theorem 2, Corollary 2, Theorems 4–5)

This module constructs explicit bounded-bit `ITER` protocols on the standard chromatic simplex
`Δ^d` achieving exact carrier-preserving chromatic isomorphisms to `Ξ_{FI_P}^1(Δ^d)` (in `1` round
with `1` bit) and `Ξ_{FI_P}^2(Δ^d)` (in `2` rounds with `d + 1` bits) for every write-read pattern
`P ∈ {IC, IAS, IIS}`, yielding formal refutations of the asymptotic lower bounds in Theorem 2,
Corollary 2, Theorem 4, and Theorem 5 of `arXiv:2509.13157`.

## Main definitions

* `Papers.arxiv_2509_13157.simplexOneRoundProtocol`: `1`-round, `1`-bit `ITER` protocol
  simulating `FI_P^1` on `Δ^d`.
* `Papers.arxiv_2509_13157.simplexTwoRoundProtocol`: `2`-round, `(d + 1)`-bit `ITER` protocol
  simulating `FI_P^2` on `Δ^d`.

## Main results

* `Papers.arxiv_2509_13157.simplexOneRoundProtocol_iso` and
  `Papers.arxiv_2509_13157.simplexTwoRoundProtocol_iso`: exact `ProtocolMapIso` equivalences
  for all `P ∈ {IC, IAS, IIS}`.
* `Papers.arxiv_2509_13157.refute_theorem_final_low` (refutation of Theorem 2,
  `theorem:final_low`, `main.tex:795-804`).
* `Papers.arxiv_2509_13157.refute_corollary_bit_complexity` (refutation of Corollary 2,
  `main.tex:807-809`).
* `Papers.arxiv_2509_13157.refute_theorem_finalbound_IC_lower` (refutation of the lower
  bound in Theorem 4, `theorem:finalbound_IC`, `main.tex:1014-1026`).
* `Papers.arxiv_2509_13157.refute_theorem_finalbound_Snap_lower` (refutation of the lower
  bound in Theorem 5, `theorem:finalbound_Snap`, `main.tex:1028-1046`).
-/

public section

namespace Papers.arxiv_2509_13157

open Finset

private theorem allows_extend {Proc : Type*} [DecidableEq Proc] (P : WriteReadPattern)
    {W U : Finset Proc} (hWU : W ⊆ U) (_hWne : W.Nonempty)
    {S : Proc → Finset Proc} (hS : P.Allows W S) :
    P.Allows U (fun p => if p ∈ W then S p else if p ∈ U then U else ∅) := by
  let S' : Proc → Finset Proc := fun p => if p ∈ W then S p else if p ∈ U then U else ∅
  have hS'_outside : ∀ p ∉ U, S' p = ∅ := fun p hp => by
    have hpW : p ∉ W := fun h => hp (hWU h)
    simp [S', hpW, hp]
  have hS'_sub : ∀ p ∈ U, S' p ⊆ U := fun p hp => by
    dsimp only [S']
    by_cases hpW : p ∈ W
    · simp only [hpW, ↓reduceIte]; exact (P.subset_of_allows hS hpW).trans hWU
    · simp [hpW, hp]
  have hS'_self : ∀ p ∈ U, p ∈ S' p := fun p hp => by
    dsimp only [S']
    by_cases hpW : p ∈ W
    · simp only [hpW, ↓reduceIte]; exact P.self_mem_of_allows hS hpW
    · simp [hpW, hp]
  cases P with
  | ic =>
    rw [WriteReadPattern.allows_ic_iff] at hS ⊢
    obtain ⟨_, _, rank, hinj, hord⟩ := hS
    let M : ℕ := W.sup rank + 1
    let L : List Proc := U.toList
    have hL_mem : ∀ p, p ∈ L ↔ p ∈ U := fun p => Finset.mem_toList
    let rank' : Proc → ℕ := fun p => if p ∈ W then rank p else M + L.idxOf p
    have hlt_M : ∀ p ∈ W, rank p < M := fun p hp =>
      Nat.lt_succ_of_le (Finset.le_sup (f := rank) hp)
    refine ⟨hS'_outside, hS'_sub, rank', ?_, ?_⟩
    · intro p hp q hq heq
      dsimp only [rank'] at heq
      by_cases hpW : p ∈ W <;> by_cases hqW : q ∈ W
      · simp only [hpW, hqW, ↓reduceIte] at heq
        exact hinj hpW hqW heq
      · simp only [hpW, hqW, ↓reduceIte] at heq
        have := hlt_M p hpW; omega
      · simp only [hpW, hqW, ↓reduceIte] at heq
        have := hlt_M q hqW; omega
      · simp only [hpW, hqW, ↓reduceIte] at heq
        have hidx : L.idxOf p = L.idxOf q := by omega
        have hp' := List.idxOf_lt_length_iff.mpr ((hL_mem p).mpr hp)
        have hq' := List.idxOf_lt_length_iff.mpr ((hL_mem q).mpr hq)
        have h1 := List.getElem_idxOf hp'
        have h2 := List.getElem_idxOf hq'
        rw [← h1, ← h2]
        congr 1
    · intro p hp q hq hle
      dsimp only [rank'] at hle
      by_cases hqW : q ∈ W
      · simp only [hqW, ↓reduceIte] at hle ⊢
        by_cases hpW : p ∈ W
        · simp only [hpW, ↓reduceIte] at hle
          exact hord p hpW q hqW hle
        · simp only [hpW, ↓reduceIte] at hle
          have := hlt_M q hqW; omega
      · simp [hqW, hq, hp]
  | ias =>
    rw [WriteReadPattern.allows_ias_iff] at hS ⊢
    refine ⟨hS'_outside, hS'_sub, hS'_self, fun p hp q hq => ?_⟩
    by_cases hpW : p ∈ W <;> by_cases hqW : q ∈ W
    · simp only [hpW, hqW, ↓reduceIte]; exact hS.containment p hpW q hqW
    · simp only [hpW, hqW, ↓reduceIte, hq]
      exact Or.inl ((hS.subset p hpW).trans hWU)
    · simp only [hpW, hqW, ↓reduceIte, hp]
      exact Or.inr ((hS.subset q hqW).trans hWU)
    · simp only [hpW, hqW, ↓reduceIte, hp, hq]
      exact Or.inl Subset.rfl
  | iis =>
    rw [WriteReadPattern.allows_iis_iff] at hS ⊢
    refine ⟨hS'_outside, hS'_sub, hS'_self, fun p hp q hq => ?_, fun p hp q hq hpq => ?_⟩
    · by_cases hpW : p ∈ W <;> by_cases hqW : q ∈ W
      · simp only [hpW, hqW, ↓reduceIte]; exact hS.containment p hpW q hqW
      · simp only [hpW, hqW, ↓reduceIte, hq]
        exact Or.inl ((hS.subset p hpW).trans hWU)
      · simp only [hpW, hqW, ↓reduceIte, hp]
        exact Or.inr ((hS.subset q hqW).trans hWU)
      · simp only [hpW, hqW, ↓reduceIte, hp, hq]
        exact Or.inl Subset.rfl
    · by_cases hpW : p ∈ W <;> by_cases hqW : q ∈ W
      · simp only [hpW, hqW, ↓reduceIte] at hpq ⊢
        exact hS.immediacy p hpW q hqW hpq
      · simp only [hpW, hqW, ↓reduceIte, hq]
        exact (hS.subset p hpW).trans hWU
      · simp only [hqW, ↓reduceIte] at hpq
        exact absurd (hS.subset q hqW hpq) hpW
      · simp only [hpW, hqW, ↓reduceIte, hp, hq]
        exact Subset.rfl

/-- `1`-round, `1`-bit protocol on `Δ^d`: every participating process writes `some ()` and records
the set of processes from which it read `some ()`. -/
def simplexOneRoundProtocol (d : ℕ) :
    IterProtocol (Fin (d + 1)) (Fin (d + 1)) (Finset (Fin (d + 1))) Unit 1 where
  initState v := {v}
  encode _ _ := some ()
  nextState _ _ view := Finset.univ.filter fun q => (view q).isSome

theorem simplexOneRoundProtocol_usesAtMostBits (d : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    (simplexOneRoundProtocol d).UsesAtMostBits b := by
  rw [IterProtocol.usesAtMostBits_iff]
  intro k
  refine ⟨Finset.univ, ?_, fun _ _ _ => Finset.mem_univ _⟩
  rw [Finset.card_univ, Fintype.card_unit]
  have h2 : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  omega

/-- For every write-read pattern `P ∈ {IC, IAS, IIS}` and `d : ℕ`, `simplexOneRoundProtocol d`
achieves an exact carrier-preserving chromatic isomorphism to `Ξ_{FI_P}^1(Δ^d)`. -/
theorem simplexOneRoundProtocol_iso (P : WriteReadPattern) (d : ℕ) :
    Nonempty (ProtocolMapIso P (simplexOneRoundProtocol d) (ChromaticComplex.stdSimplex d) 1) := by
  have hsub_eq : ∀ (sub : PreAbstractSimplicialComplex (Fin (d + 1)))
      (hsub : sub ≤ (ChromaticComplex.stdSimplex d).complex),
      ((simplexOneRoundProtocol d).protocolComplexOn P
          (ChromaticComplex.stdSimplex d) sub).complex =
        (fiStep P ((ChromaticComplex.stdSimplex d).subcomplex sub hsub)).complex := by
    intro sub hsub
    ext τ
    change τ ∈ ((simplexOneRoundProtocol d).protocolComplexOn P
        (ChromaticComplex.stdSimplex d) sub).complex ↔
      τ ∈ (fiStep P ((ChromaticComplex.stdSimplex d).subcomplex sub hsub)).complex
    rw [IterProtocol.mem_protocolComplexOn_iff, mem_fiStep_iff]
    simp only [ChromaticComplex.subcomplex_complex, ChromaticComplex.subcomplex_color]
    have hcol_img : ∀ σ : Finset (Fin (d + 1)),
        σ.image (ChromaticComplex.stdSimplex d).color = σ := fun σ => by
      ext q; simp [ChromaticComplex.color_stdSimplex]
    have hrun_eq : ∀ (σ : Finset (Fin (d + 1))) (hσ : σ ∈ (ChromaticComplex.stdSimplex d).complex)
        (sched : Fin (d + 1) → Finset (Fin (d + 1))) (p : Fin (d + 1)),
        (simplexOneRoundProtocol d).runFinal (fun _ => sched)
            ((simplexOneRoundProtocol d).initStateOn (ChromaticComplex.stdSimplex d) σ) p =
          if p ∈ σ then some (σ.filter fun q => q ∈ sched p) else none := by
      intro σ hσ sched p
      rw [IterProtocol.runFinal_eq, IterProtocol.runPrefix_succ, IterProtocol.runPrefix_zero]
      by_cases hp : p ∈ σ
      · have hp_init := (simplexOneRoundProtocol d).initStateOn_eq_some hσ hp
        rw [ChromaticComplex.color_stdSimplex] at hp_init
        rw [IterProtocol.runRound_some _ _ _ hp_init]
        simp only [hp, ↓reduceIte]
        congr 1
        change (Finset.univ.filter fun q =>
          (if q ∈ sched p then
            ((simplexOneRoundProtocol d).initStateOn (ChromaticComplex.stdSimplex d) σ q).bind
              ((simplexOneRoundProtocol d).encode 0)
           else none).isSome) = _
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hqs : q ∈ sched p
        · simp only [hqs, ↓reduceIte, and_true]
          by_cases hqσ : q ∈ σ
          · have hqi := (simplexOneRoundProtocol d).initStateOn_eq_some hσ hqσ
            rw [ChromaticComplex.color_stdSimplex] at hqi
            rw [hqi]
            simp [simplexOneRoundProtocol, hqσ]
          · have hqi := (simplexOneRoundProtocol d).initStateOn_eq_none
              (I := ChromaticComplex.stdSimplex d) (σ := σ) (p := q)
              (by rw [hcol_img]; exact hqσ)
            rw [hqi]
            simp [hqσ]
        · simp [hqs]
      · have hp_init := (simplexOneRoundProtocol d).initStateOn_eq_none
          (I := ChromaticComplex.stdSimplex d) (σ := σ) (p := p) (by rw [hcol_img]; exact hp)
        rw [IterProtocol.runRound_none _ _ _ hp_init]
        simp only [hp, ↓reduceIte]
    constructor
    · rintro ⟨hne, σ, hσ_sub, hσ_I, scheds, hallows, hτ⟩
      refine ⟨hne, σ, hσ_sub, scheds 0, hallows 0, fun x hx => ?_⟩
      have hx' := hτ x hx
      have hsched_eq : scheds = (fun _ => scheds 0) := by
        funext k; fin_cases k; rfl
      rw [hsched_eq, hrun_eq σ hσ_I (scheds 0) x.1] at hx'
      by_cases hxσ : x.1 ∈ σ
      · simp only [hxσ, ↓reduceIte, Option.some.injEq] at hx'
        refine ⟨by rw [hcol_img]; exact hxσ, ?_⟩
        rw [← hx']
        ext q; simp [ChromaticComplex.color_stdSimplex]
      · simp only [hxσ, ↓reduceIte] at hx'; cases hx'
    · rintro ⟨hne, σ, hσ_sub, S, hS, hτ⟩
      have hσ_I : σ ∈ (ChromaticComplex.stdSimplex d).complex := hsub hσ_sub
      refine ⟨hne, σ, hσ_sub, hσ_I, fun _ => S, fun _ => hS, fun x hx => ?_⟩
      obtain ⟨hxU, hx2⟩ := hτ x hx
      rw [hcol_img] at hxU
      rw [hrun_eq σ hσ_I S x.1]
      simp only [hxU, ↓reduceIte, Option.some.injEq, hx2]
      ext q; simp [ChromaticComplex.color_stdSimplex]
  have hsub_full : (ChromaticComplex.stdSimplex d).subcomplex
      (ChromaticComplex.stdSimplex d).complex le_rfl = ChromaticComplex.stdSimplex d := by
    ext τ <;> simp
  have hfull_eq : ((simplexOneRoundProtocol d).protocolComplex P
      (ChromaticComplex.stdSimplex d)).complex =
      (fiStep P (ChromaticComplex.stdSimplex d)).complex := by
    rw [IterProtocol.protocolComplex_eq_protocolComplexOn,
      hsub_eq (ChromaticComplex.stdSimplex d).complex le_rfl, hsub_full]
  refine ⟨⟨⟨id, id, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro v _
    rw [iterFIStep_succ, fiStep_color, IterProtocol.protocolComplex_color]
    rfl
  · intro σ hσ
    rw [iterFIStep_succ, iterFIStep_zero]
    have hσ' : σ ∈ (fiStep P (ChromaticComplex.stdSimplex d)).complex := hfull_eq ▸ hσ
    have himg : σ.image (id : _ → ChVertex (Fin (d + 1)) (Fin (d + 1)) 1) = σ := Finset.image_id
    exact himg.symm ▸ hσ'
  · intro τ hτ
    rw [iterFIStep_succ, iterFIStep_zero] at hτ
    have hτ' : τ ∈ ((simplexOneRoundProtocol d).protocolComplex P
        (ChromaticComplex.stdSimplex d)).complex := hfull_eq.symm ▸ hτ
    have himg : τ.image (id : ChVertex (Fin (d + 1)) (Fin (d + 1)) 1 → _) = τ := Finset.image_id
    exact himg.symm ▸ hτ'
  · intro sub hsub τ hτ
    rw [iterFIStep_succ, iterFIStep_zero]
    have hτ' : τ ∈ (fiStep P ((ChromaticComplex.stdSimplex d).subcomplex sub hsub)).complex :=
      (hsub_eq sub hsub) ▸ hτ
    have himg : τ.image (id : _ → ChVertex (Fin (d + 1)) (Fin (d + 1)) 1) = τ := Finset.image_id
    exact himg.symm ▸ hτ'
  · intro sub hsub τ hτ
    rw [iterFIStep_succ, iterFIStep_zero] at hτ
    have hτ' : τ ∈ ((simplexOneRoundProtocol d).protocolComplexOn P
        (ChromaticComplex.stdSimplex d) sub).complex := (hsub_eq sub hsub).symm ▸ hτ
    have himg : τ.image (id : ChVertex (Fin (d + 1)) (Fin (d + 1)) 1 → _) = τ := Finset.image_id
    exact himg.symm ▸ hτ'

/-- Local state of `simplexTwoRoundProtocol d`: tracks the process ID, round-1 view, and round-2
full-information view. -/
inductive TwoRoundState (d : ℕ) : Type
  | init (v : Fin (d + 1))
  | after1 (v : Fin (d + 1)) (view1 : Finset (Fin (d + 1)))
  | after2 (v : Fin (d + 1)) (view2 : Finset (Fin (d + 1) × Finset (Fin (d + 1))))
  deriving DecidableEq

/-- `2`-round, `(d + 1)`-bit protocol on `Δ^d`:
- in round 0, every process writes `some ∅` and records its round-0 full-information view `view1`;
- in round 1, process `p` writes `some (view1.erase p)` (which never equals `Finset.univ`, so the
  non-`⊥` image has cardinality `≤ 2^(d + 1) - 1`), and each reader reconstructs `q`'s exact
  round-0 view as `insert q (view1_q.erase q) = view1_q`. -/
def simplexTwoRoundProtocol (d : ℕ) :
    IterProtocol (Fin (d + 1)) (Fin (d + 1)) (TwoRoundState d) (Finset (Fin (d + 1))) 2 where
  initState v := .init v
  encode k st :=
    match k.val, st with
    | 0, _ => some ∅
    | _, .after1 v view1 => some (view1.erase v)
    | _, _ => some ∅
  nextState k st view :=
    match k.val, st with
    | 0, .init v => .after1 v (Finset.univ.filter fun q => (view q).isSome)
    | _, .after1 v _ =>
      .after2 v ((Finset.univ.filter fun q => (view q).isSome).image fun q =>
        (q, insert q ((view q).getD ∅)))
    | _, s => s

theorem simplexTwoRoundProtocol_usesAtMostBits (d : ℕ) :
    (simplexTwoRoundProtocol d).UsesAtMostBits (d + 1) := by
  rw [IterProtocol.usesAtMostBits_iff]
  intro k
  let F : Finset (Finset (Fin (d + 1))) := Finset.univ.erase Finset.univ
  refine ⟨F, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  · intro s e he
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ e⟩
    fin_cases k
    · simp only [simplexTwoRoundProtocol, Option.some.injEq] at he
      subst he
      intro huniv
      have h0 : (0 : Fin (d + 1)) ∈ (∅ : Finset (Fin (d + 1))) := huniv ▸ Finset.mem_univ 0
      exact Finset.notMem_empty 0 h0
    · cases s with
      | init v =>
        simp only [simplexTwoRoundProtocol, Option.some.injEq] at he
        subst he
        intro huniv
        have h0 : (0 : Fin (d + 1)) ∈ (∅ : Finset (Fin (d + 1))) := huniv ▸ Finset.mem_univ 0
        exact Finset.notMem_empty 0 h0
      | after1 v view1 =>
        simp only [simplexTwoRoundProtocol, Option.some.injEq] at he
        subst he
        intro huniv
        have hv : v ∈ view1.erase v := huniv ▸ Finset.mem_univ v
        exact (Finset.mem_erase.mp hv).1 rfl
      | after2 v view2 =>
        simp only [simplexTwoRoundProtocol, Option.some.injEq] at he
        subst he
        intro huniv
        have h0 : (0 : Fin (d + 1)) ∈ (∅ : Finset (Fin (d + 1))) := huniv ▸ Finset.mem_univ 0
        exact Finset.notMem_empty 0 h0

private def twoRoundToFI {d : ℕ} :
    Fin (d + 1) × TwoRoundState d →
      Fin (d + 1) × Finset (Fin (d + 1) × Finset (Fin (d + 1)))
  | (p, .after2 _ v2) => (p, v2)
  | (p, _) => (p, ∅)

private def twoRoundFromFI {d : ℕ} :
    Fin (d + 1) × Finset (Fin (d + 1) × Finset (Fin (d + 1))) →
      Fin (d + 1) × TwoRoundState d
  | (p, v2) => (p, .after2 p v2)

private theorem simplexTwoRound_runFinal_eq (P : WriteReadPattern) (d : ℕ)
    {σ : Finset (Fin (d + 1))} (hσ : σ ∈ (ChromaticComplex.stdSimplex d).complex)
    (scheds : Fin 2 → (Fin (d + 1) → Finset (Fin (d + 1))))
    (h0 : P.Allows σ (scheds 0)) (p : Fin (d + 1)) :
    (simplexTwoRoundProtocol d).runFinal scheds
        ((simplexTwoRoundProtocol d).initStateOn (ChromaticComplex.stdSimplex d) σ) p =
      if p ∈ σ then
        some (.after2 p ((σ.filter fun q => q ∈ scheds 1 p).image fun q =>
          (q, σ.filter fun u => u ∈ scheds 0 q)))
      else none := by
  have hcol_img : σ.image (ChromaticComplex.stdSimplex d).color = σ := by
    ext q; simp [ChromaticComplex.color_stdSimplex]
  have hround1 : ∀ q : Fin (d + 1),
      (simplexTwoRoundProtocol d).runPrefix scheds
          ((simplexTwoRoundProtocol d).initStateOn (ChromaticComplex.stdSimplex d) σ) 1
          (by omega) q =
        if q ∈ σ then some (.after1 q (σ.filter fun u => u ∈ scheds 0 q)) else none := by
    intro q
    rw [IterProtocol.runPrefix_succ, IterProtocol.runPrefix_zero]
    by_cases hq : q ∈ σ
    · have hqi := (simplexTwoRoundProtocol d).initStateOn_eq_some hσ hq
      rw [ChromaticComplex.color_stdSimplex] at hqi
      rw [IterProtocol.runRound_some _ _ _ hqi]
      simp only [hq, ↓reduceIte]
      change some (TwoRoundState.after1 q (Finset.univ.filter fun u =>
        (if u ∈ scheds 0 q then
          ((simplexTwoRoundProtocol d).initStateOn (ChromaticComplex.stdSimplex d) σ u).bind
            ((simplexTwoRoundProtocol d).encode 0)
         else none).isSome)) = _
      congr 2; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hu : u ∈ scheds 0 q
      · simp only [hu, ↓reduceIte, and_true]
        by_cases huσ : u ∈ σ
        · have hui := (simplexTwoRoundProtocol d).initStateOn_eq_some hσ huσ
          rw [ChromaticComplex.color_stdSimplex] at hui
          rw [hui]
          simp [simplexTwoRoundProtocol, huσ]
        · have hui := (simplexTwoRoundProtocol d).initStateOn_eq_none
            (I := ChromaticComplex.stdSimplex d) (σ := σ) (p := u) (by rw [hcol_img]; exact huσ)
          rw [hui]
          simp [huσ]
      · simp [hu]
    · have hqi := (simplexTwoRoundProtocol d).initStateOn_eq_none
        (I := ChromaticComplex.stdSimplex d) (σ := σ) (p := q) (by rw [hcol_img]; exact hq)
      rw [IterProtocol.runRound_none _ _ _ hqi]
      simp only [hq, ↓reduceIte]
  rw [IterProtocol.runFinal_eq, IterProtocol.runPrefix_succ]
  by_cases hp : p ∈ σ
  · have hp1 := hround1 p
    simp only [hp, ↓reduceIte] at hp1
    rw [IterProtocol.runRound_some _ _ _ hp1]
    simp only [hp, ↓reduceIte]
    change some (TwoRoundState.after2 p ((Finset.univ.filter fun q =>
      (if q ∈ scheds 1 p then
        ((simplexTwoRoundProtocol d).runPrefix scheds
          ((simplexTwoRoundProtocol d).initStateOn (ChromaticComplex.stdSimplex d) σ) 1
          (by omega) q).bind ((simplexTwoRoundProtocol d).encode 1)
       else none).isSome).image fun q =>
      (q, insert q ((if q ∈ scheds 1 p then
        ((simplexTwoRoundProtocol d).runPrefix scheds
          ((simplexTwoRoundProtocol d).initStateOn (ChromaticComplex.stdSimplex d) σ) 1
          (by omega) q).bind ((simplexTwoRoundProtocol d).encode 1)
       else none).getD ∅)))) = _
    congr 2
    have hfilt : (Finset.univ.filter fun q : Fin (d + 1) =>
        (if q ∈ scheds 1 p then
          ((simplexTwoRoundProtocol d).runPrefix scheds
            ((simplexTwoRoundProtocol d).initStateOn (ChromaticComplex.stdSimplex d) σ) 1
            (by omega) q).bind ((simplexTwoRoundProtocol d).encode 1)
        else none).isSome) = σ.filter fun q => q ∈ scheds 1 p := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hround1 q]
      by_cases hq1 : q ∈ scheds 1 p <;> by_cases hqσ : q ∈ σ <;>
        simp [hq1, hqσ, simplexTwoRoundProtocol]
    rw [hfilt]
    refine Finset.image_congr fun q hq => ?_
    have hq_f := Finset.mem_filter.mp hq
    rw [hround1 q]
    simp only [hq_f.2, hq_f.1, ↓reduceIte, Option.bind_some, simplexTwoRoundProtocol,
      Option.getD_some]
    congr 1
    exact Finset.insert_erase (Finset.mem_filter.mpr ⟨hq_f.1, P.self_mem_of_allows h0 hq_f.1⟩)
  · have hp1 := hround1 p
    simp only [hp, ↓reduceIte] at hp1
    rw [IterProtocol.runRound_none _ _ _ hp1]
    simp only [hp, ↓reduceIte]

/-- For every write-read pattern `P ∈ {IC, IAS, IIS}` and `d : ℕ`, `simplexTwoRoundProtocol d`
achieves an exact carrier-preserving chromatic isomorphism to `Ξ_{FI_P}^2(Δ^d)`. -/
theorem simplexTwoRoundProtocol_iso (P : WriteReadPattern) (d : ℕ) :
    Nonempty (ProtocolMapIso P (simplexTwoRoundProtocol d) (ChromaticComplex.stdSimplex d) 2) := by
  have hcol_img : ∀ σ : Finset (Fin (d + 1)),
      σ.image (ChromaticComplex.stdSimplex d).color = σ := fun σ => by
    ext q; simp [ChromaticComplex.color_stdSimplex]
  have hmap_sub : ∀ (sub : PreAbstractSimplicialComplex (Fin (d + 1)))
      (hsub : sub ≤ (ChromaticComplex.stdSimplex d).complex)
      (τ : Finset (Fin (d + 1) × TwoRoundState d)),
      τ ∈ ((simplexTwoRoundProtocol d).protocolComplexOn P
          (ChromaticComplex.stdSimplex d) sub).complex →
        τ.image twoRoundToFI ∈
          (fiStep P (fiStep P ((ChromaticComplex.stdSimplex d).subcomplex sub hsub))).complex := by
    intro sub hsub τ hτ
    rw [IterProtocol.mem_protocolComplexOn_iff] at hτ
    obtain ⟨hne, σ, hσ_sub, hσ_I, scheds, hallows, hrun⟩ := hτ
    have h0 : P.Allows σ (scheds 0) := by simpa only [hcol_img] using hallows 0
    have h1 : P.Allows σ (scheds 1) := by simpa only [hcol_img] using hallows 1
    let σ₁ : Finset (Fin (d + 1) × Finset (Fin (d + 1))) :=
      σ.image fun q => (q, σ.filter fun u => u ∈ scheds 0 q)
    have hσ₁_mem : σ₁ ∈
        (fiStep P ((ChromaticComplex.stdSimplex d).subcomplex sub hsub)).complex := by
      rw [mem_fiStep_iff]
      simp only [ChromaticComplex.subcomplex_complex, ChromaticComplex.subcomplex_color, hcol_img]
      refine ⟨((ChromaticComplex.stdSimplex d).complex.isRelLowerSet_faces hσ_I).1.image _,
        σ, hσ_sub, scheds 0, h0, fun x hx => ?_⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨hq, ?_⟩
      ext u; simp [ChromaticComplex.color_stdSimplex]
    have hσ₁_col : σ₁.image (fiStep P
        ((ChromaticComplex.stdSimplex d).subcomplex sub hsub)).color = σ := by
      rw [fiStep_color]
      ext q
      simp only [σ₁, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact hu
      · intro hq; exact ⟨(q, σ.filter fun u => u ∈ scheds 0 q), ⟨q, hq, rfl⟩, rfl⟩
    rw [mem_fiStep_iff]
    refine ⟨hne.image _, σ₁, hσ₁_mem, scheds 1, hσ₁_col.symm ▸ h1, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hz_run := hrun z hz
    rw [simplexTwoRound_runFinal_eq P d hσ_I scheds h0 z.1] at hz_run
    by_cases hzσ : z.1 ∈ σ
    · simp only [hzσ, ↓reduceIte, Option.some.injEq] at hz_run
      rcases z with ⟨p, st⟩
      dsimp only at hz_run hzσ
      rw [← hz_run]
      refine ⟨hσ₁_col.symm ▸ hzσ, ?_⟩
      simp only [twoRoundToFI, fiStep_color]
      ext x
      simp only [σ₁, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨q, ⟨hqσ, hq1⟩, rfl⟩
        exact ⟨⟨q, hqσ, rfl⟩, hq1⟩
      · rintro ⟨⟨q, hqσ, rfl⟩, hq1⟩
        exact ⟨q, ⟨hqσ, hq1⟩, rfl⟩
    · simp only [hzσ, ↓reduceIte] at hz_run; cases hz_run
  have hinv_sub : ∀ (sub : PreAbstractSimplicialComplex (Fin (d + 1)))
      (hsub : sub ≤ (ChromaticComplex.stdSimplex d).complex)
      (τ : Finset (Fin (d + 1) × Finset (Fin (d + 1) × Finset (Fin (d + 1))))),
      τ ∈ (fiStep P (fiStep P ((ChromaticComplex.stdSimplex d).subcomplex sub hsub))).complex →
        τ.image twoRoundFromFI ∈
          ((simplexTwoRoundProtocol d).protocolComplexOn P
            (ChromaticComplex.stdSimplex d) sub).complex := by
    intro sub hsub τ hτ
    rw [mem_fiStep_iff] at hτ
    obtain ⟨hne, σ₁, hσ₁, S₁, hS₁, hview₁⟩ := hτ
    rw [mem_fiStep_iff] at hσ₁
    obtain ⟨hσ₁_ne, σ, hσ_sub, S₀, hS₀, hview₀⟩ := hσ₁
    simp only [ChromaticComplex.subcomplex_complex, ChromaticComplex.subcomplex_color, hcol_img,
      fiStep_color] at hσ_sub hS₀ hview₀ hS₁ hview₁
    have hσ_I : σ ∈ (ChromaticComplex.stdSimplex d).complex := hsub hσ_sub
    let W : Finset (Fin (d + 1)) := σ₁.image Prod.fst
    have hWU : W ⊆ σ := by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      exact (hview₀ x hx).1
    have hWne : W.Nonempty := hσ₁_ne.image Prod.fst
    let S₁' : Fin (d + 1) → Finset (Fin (d + 1)) :=
      fun p => if p ∈ W then S₁ p else if p ∈ σ then σ else ∅
    have hS₁' : P.Allows σ S₁' := allows_extend P hWU hWne hS₁
    let scheds : Fin 2 → (Fin (d + 1) → Finset (Fin (d + 1))) := fun k =>
      if k.val = 0 then S₀ else S₁'
    have hallows : ∀ k : Fin 2,
        P.Allows (σ.image (ChromaticComplex.stdSimplex d).color) (scheds k) := by
      intro k; rw [hcol_img]
      fin_cases k
      · exact hS₀
      · exact hS₁'
    rw [IterProtocol.mem_protocolComplexOn_iff]
    refine ⟨hne.image _, σ, hσ_sub, hσ_I, scheds, hallows, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hzW, hz2⟩ := hview₁ z hz
    have hzσ : z.1 ∈ σ := hWU hzW
    dsimp only [twoRoundFromFI]
    rw [simplexTwoRound_runFinal_eq P d hσ_I scheds hS₀ z.1]
    simp only [hzσ, ↓reduceIte, Option.some.injEq, scheds, Fin.val_one, one_ne_zero,
      Fin.val_zero]
    congr 1
    rw [hz2]
    ext x
    have hzW' : z.1 ∈ W := hzW
    simp only [Finset.mem_image, Finset.mem_filter, S₁', hzW', ↓reduceIte]
    constructor
    · rintro ⟨q, ⟨hqσ, hqS₁⟩, rfl⟩
      have hqW : q ∈ W := P.subset_of_allows hS₁ hzW hqS₁
      obtain ⟨x', hx', hxq⟩ := Finset.mem_image.mp hqW
      have hx'2 := (hview₀ x' hx').2
      have hx'_eq : x' = (q, σ.filter fun u => u ∈ S₀ q) := by
        refine Prod.ext hxq ?_
        rw [hx'2, hxq]
        ext u; simp [ChromaticComplex.color_stdSimplex]
      exact ⟨hx'_eq ▸ hx', hqS₁⟩
    · rintro ⟨hxσ₁, hxS₁⟩
      refine ⟨x.1, ⟨(hview₀ x hxσ₁).1, hxS₁⟩, ?_⟩
      refine Prod.ext rfl ?_
      rw [(hview₀ x hxσ₁).2]
      ext u; simp [ChromaticComplex.color_stdSimplex]
  have hsub_full : (ChromaticComplex.stdSimplex d).subcomplex
      (ChromaticComplex.stdSimplex d).complex le_rfl = ChromaticComplex.stdSimplex d := by
    ext τ <;> simp
  have hleft_inv : ∀ v : Fin (d + 1) × TwoRoundState d,
      ((simplexTwoRoundProtocol d).protocolComplex P (ChromaticComplex.stdSimplex d)).IsVertex v →
        twoRoundFromFI (twoRoundToFI v) = v := by
    intro v hv
    rw [ChromaticComplex.isVertex_iff, IterProtocol.mem_protocolComplex_iff] at hv
    obtain ⟨-, σ, hσ, scheds, hallows, hrun⟩ := hv
    have hv_run := hrun v (Finset.mem_singleton_self v)
    have h0 : P.Allows σ (scheds 0) := by simpa only [hcol_img] using hallows 0
    rw [simplexTwoRound_runFinal_eq P d hσ scheds h0 v.1] at hv_run
    by_cases hvσ : v.1 ∈ σ
    · simp only [hvσ, ↓reduceIte, Option.some.injEq] at hv_run
      rcases v with ⟨p, st⟩
      dsimp only at hv_run
      rw [← hv_run]
      rfl
    · simp only [hvσ, ↓reduceIte] at hv_run; cases hv_run
  have hright_inv : ∀ w : Fin (d + 1) × Finset (Fin (d + 1) × Finset (Fin (d + 1))),
      (iterFIStep P (ChromaticComplex.stdSimplex d) 2).IsVertex w →
        twoRoundToFI (twoRoundFromFI w) = w := fun ⟨_, _⟩ _ => rfl
  refine ⟨⟨⟨twoRoundToFI, twoRoundFromFI, hleft_inv, hright_inv, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · rintro ⟨p, st⟩ _
    rw [iterFIStep_succ, fiStep_color, IterProtocol.protocolComplex_color]
    cases st <;> rfl
  · intro τ hτ
    rw [IterProtocol.protocolComplex_eq_protocolComplexOn] at hτ
    rw [iterFIStep_succ, iterFIStep_succ, iterFIStep_zero, ← hsub_full]
    exact hmap_sub (ChromaticComplex.stdSimplex d).complex le_rfl τ hτ
  · intro τ hτ
    rw [IterProtocol.protocolComplex_eq_protocolComplexOn]
    rw [iterFIStep_succ, iterFIStep_succ, iterFIStep_zero, ← hsub_full] at hτ
    exact hinv_sub (ChromaticComplex.stdSimplex d).complex le_rfl τ hτ
  · intro sub hsub τ hτ
    rw [iterFIStep_succ, iterFIStep_succ, iterFIStep_zero]
    exact hmap_sub sub hsub τ hτ
  · intro sub hsub τ hτ
    rw [iterFIStep_succ, iterFIStep_succ, iterFIStep_zero] at hτ
    exact hinv_sub sub hsub τ hτ

/-! ### Refutations of Theorem 2, Corollary 2, Theorem 4 (Lower), and Theorem 5 (Lower) -/

private theorem exists_nat_two_pow_gt (M : ℝ) : ∃ n : ℕ, M < (2 : ℝ) ^ n := by
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine ⟨n, hn.trans_le ?_⟩
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

private theorem exists_nat_factorial_gt (M : ℝ) : ∃ n : ℕ, M < (n.factorial : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine ⟨max n 1, ?_⟩
  have hle : n ≤ (max n 1).factorial :=
    (le_max_left n 1).trans (Nat.self_le_factorial (max n 1))
  exact hn.trans_le (by exact_mod_cast hle)

/-- **Refutation of Theorem 2** (`theorem:final_low`, `main.tex:795-804`):
Theorem 2 claims that for `n`-dimensional `I` (`n > 2`) and `r > 0`, every `b`-bit `A ∈ ITER`
with `Ξ_A(I) ≅ Ξ_{FI_P}^r(I)` requires `Ω((n!)^(r - 1) * 2^(n - b))` rounds.
For every write-read pattern `P ∈ {IC, IAS, IIS}`, no asymptotic lower bound constant `C > 0`
and threshold `N` can hold on `Δ^n`, refuting Theorem 2 both at `(r = 1, b = 1)` (via
`simplexOneRoundProtocol n`, `R = 1`) and at `(r = 2, b = n + 1)` (via
`simplexTwoRoundProtocol n`, `R = 2`). -/
theorem refute_theorem_final_low (P : WriteReadPattern) :
    (¬ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, max 2 N < n →
      (ChromaticComplex.stdSimplex n).HasDim n →
      (simplexOneRoundProtocol n).UsesAtMostBits 1 →
      Nonempty (ProtocolMapIso P (simplexOneRoundProtocol n)
        (ChromaticComplex.stdSimplex n) 1) →
      C * ((n.factorial : ℝ) ^ (1 - 1) * (2 : ℝ) ^ ((n : ℤ) - 1)) ≤ (1 : ℝ)) ∧
    (¬ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, max 2 N < n →
      (ChromaticComplex.stdSimplex n).HasDim n →
      (simplexTwoRoundProtocol n).UsesAtMostBits (n + 1) →
      Nonempty (ProtocolMapIso P (simplexTwoRoundProtocol n)
        (ChromaticComplex.stdSimplex n) 2) →
      C * ((n.factorial : ℝ) ^ (2 - 1) * (2 : ℝ) ^ ((n : ℤ) - (n + 1 : ℤ))) ≤ (2 : ℝ)) := by
  constructor
  · rintro ⟨C, hC, N, hbound⟩
    obtain ⟨k, hk⟩ := exists_nat_two_pow_gt (1 / C)
    let n := max (max 2 N + 1) (k + 1)
    have hn_gt : max 2 N < n := by omega
    have hkn : k ≤ n - 1 := by omega
    have hle := hbound n hn_gt (ChromaticComplex.stdSimplex_hasDim n)
      (simplexOneRoundProtocol_usesAtMostBits n le_rfl)
      (simplexOneRoundProtocol_iso P n)
    have hpow : (2 : ℝ) ^ ((n : ℤ) - 1) = (2 : ℝ) ^ (n - 1) := by
      have heq : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
      rw [heq, zpow_natCast]
    rw [Nat.sub_self, pow_zero, one_mul, hpow] at hle
    have h2ge : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (n - 1) :=
      pow_le_pow_right₀ (by norm_num) hkn
    have h1 : 1 < C * (2 : ℝ) ^ k := (div_lt_iff₀ hC).mp hk |>.trans_eq (mul_comm _ _)
    have h2 : C * (2 : ℝ) ^ k ≤ C * (2 : ℝ) ^ (n - 1) := mul_le_mul_of_nonneg_left h2ge hC.le
    linarith
  · rintro ⟨C, hC, N, hbound⟩
    obtain ⟨k, hk⟩ := exists_nat_factorial_gt (4 / C)
    let n := max (max 2 N + 1) k
    have hn_gt : max 2 N < n := by omega
    have hkn : k ≤ n := le_max_right _ _
    have hle := hbound n hn_gt (ChromaticComplex.stdSimplex_hasDim n)
      (simplexTwoRoundProtocol_usesAtMostBits n)
      (simplexTwoRoundProtocol_iso P n)
    have hexp : ((n : ℤ) - (n + 1 : ℤ)) = -1 := by omega
    rw [show 2 - 1 = 1 from rfl, pow_one, hexp, zpow_neg_one] at hle
    have hfac_ge : (k.factorial : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hkn
    have h1 : 4 < C * (k.factorial : ℝ) := (div_lt_iff₀ hC).mp hk |>.trans_eq (mul_comm _ _)
    have h2 : C * (k.factorial : ℝ) ≤ C * (n.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hfac_ge hC.le
    linarith

/-- **Refutation of Corollary 2** (`main.tex:807-809`):
Corollary 2 claims that (a) performing one round per FI iteration requires `Ω(r * n * log n)`
bits, and (b) using `2` bits requires `Ω((n!)^(r - 1) * 2^n)` rounds.
For every `P ∈ {IC, IAS, IIS}`, no asymptotic lower bound constant `C > 0` and threshold `N` can
hold for either claim on `Δ^n`:
- for `r = 2`, `simplexTwoRoundProtocol n` performs `2` rounds (`1` per FI iteration) with
  `b = n + 1` bits;
- for `r = 1`, `simplexOneRoundProtocol n` uses `1 ≤ 2` bits and `R = 1` round. -/
theorem refute_corollary_bit_complexity (P : WriteReadPattern) :
    (¬ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, max 2 N < n →
      (ChromaticComplex.stdSimplex n).HasDim n →
      (simplexTwoRoundProtocol n).UsesAtMostBits (n + 1) →
      Nonempty (ProtocolMapIso P (simplexTwoRoundProtocol n)
        (ChromaticComplex.stdSimplex n) 2) →
      C * (2 * (n : ℝ) * Real.log (n : ℝ)) ≤ ((n + 1 : ℕ) : ℝ)) ∧
    (¬ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, max 2 N < n →
      (ChromaticComplex.stdSimplex n).HasDim n →
      (simplexOneRoundProtocol n).UsesAtMostBits 2 →
      Nonempty (ProtocolMapIso P (simplexOneRoundProtocol n)
        (ChromaticComplex.stdSimplex n) 1) →
      C * ((n.factorial : ℝ) ^ (1 - 1) * (2 : ℝ) ^ n) ≤ (1 : ℝ)) := by
  constructor
  · rintro ⟨C, hC, N, hbound⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (1 / C))
    let n := max (max 2 N + 1) k
    have hn_gt : max 2 N < n := by omega
    have hkn : k ≤ n := le_max_right _ _
    have hexp_lt : Real.exp (1 / C) < (n : ℝ) :=
      hk.trans_le (by exact_mod_cast hkn)
    have hlog_gt : 1 / C < Real.log (n : ℝ) := by
      rw [← Real.log_exp (1 / C)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_lt
    have hle := hbound n hn_gt (ChromaticComplex.stdSimplex_hasDim n)
      (simplexTwoRoundProtocol_usesAtMostBits n)
      (simplexTwoRoundProtocol_iso P n)
    have h1 : 1 < C * Real.log (n : ℝ) := (div_lt_iff₀ hC).mp hlog_gt |>.trans_eq (mul_comm _ _)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
      have : 2 ≤ n := by omega
      exact_mod_cast this
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hle
    nlinarith
  · rintro ⟨C, hC, N, hbound⟩
    obtain ⟨k, hk⟩ := exists_nat_two_pow_gt (1 / C)
    let n := max (max 2 N + 1) k
    have hn_gt : max 2 N < n := by omega
    have hkn : k ≤ n := le_max_right _ _
    have hle := hbound n hn_gt (ChromaticComplex.stdSimplex_hasDim n)
      (simplexOneRoundProtocol_usesAtMostBits n (by norm_num))
      (simplexOneRoundProtocol_iso P n)
    rw [Nat.sub_self, pow_zero, one_mul] at hle
    have h2ge : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hkn
    have h1 : 1 < C * (2 : ℝ) ^ k := (div_lt_iff₀ hC).mp hk |>.trans_eq (mul_comm _ _)
    have h2 : C * (2 : ℝ) ^ k ≤ C * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left h2ge hC.le
    linarith

private theorem refute_finalbound_lower_aux (P : WriteReadPattern) :
    (¬ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, max 2 N < n →
      (ChromaticComplex.stdSimplex (n - 1)).HasDim (n - 1) →
      (simplexOneRoundProtocol (n - 1)).UsesAtMostBits 1 →
      Nonempty (ProtocolMapIso P (simplexOneRoundProtocol (n - 1))
        (ChromaticComplex.stdSimplex (n - 1)) 1) →
      C * ((n.factorial : ℝ) ^ (1 - 1) * (2 : ℝ) ^ ((n : ℤ) - 1)) ≤ (1 : ℝ)) ∧
    (¬ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, max 2 N < n →
      (ChromaticComplex.stdSimplex (n - 1)).HasDim (n - 1) →
      (simplexTwoRoundProtocol (n - 1)).UsesAtMostBits n →
      Nonempty (ProtocolMapIso P (simplexTwoRoundProtocol (n - 1))
        (ChromaticComplex.stdSimplex (n - 1)) 2) →
      C * ((n.factorial : ℝ) ^ (2 - 1) * (2 : ℝ) ^ ((n : ℤ) - (n : ℤ))) ≤ (2 : ℝ)) := by
  constructor
  · rintro ⟨C, hC, N, hbound⟩
    obtain ⟨k, hk⟩ := exists_nat_two_pow_gt (1 / C)
    let n := max (max 2 N + 1) (k + 1)
    have hn_gt : max 2 N < n := by omega
    have hkn : k ≤ n - 1 := by omega
    have hle := hbound n hn_gt (ChromaticComplex.stdSimplex_hasDim (n - 1))
      (simplexOneRoundProtocol_usesAtMostBits (n - 1) le_rfl)
      (simplexOneRoundProtocol_iso P (n - 1))
    have hpow : (2 : ℝ) ^ ((n : ℤ) - 1) = (2 : ℝ) ^ (n - 1) := by
      have heq : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
      rw [heq, zpow_natCast]
    rw [Nat.sub_self, pow_zero, one_mul, hpow] at hle
    have h2ge : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) hkn
    have h1 : 1 < C * (2 : ℝ) ^ k := (div_lt_iff₀ hC).mp hk |>.trans_eq (mul_comm _ _)
    have h2 : C * (2 : ℝ) ^ k ≤ C * (2 : ℝ) ^ (n - 1) := mul_le_mul_of_nonneg_left h2ge hC.le
    linarith
  · rintro ⟨C, hC, N, hbound⟩
    obtain ⟨k, hk⟩ := exists_nat_factorial_gt (2 / C)
    let n := max (max 2 N + 1) k
    have hn_gt : max 2 N < n := by omega
    have hkn : k ≤ n := le_max_right _ _
    have hbits : (simplexTwoRoundProtocol (n - 1)).UsesAtMostBits n := by
      have h1 : n - 1 + 1 = n := by omega
      simpa only [h1] using simplexTwoRoundProtocol_usesAtMostBits (n - 1)
    have hle := hbound n hn_gt (ChromaticComplex.stdSimplex_hasDim (n - 1))
      hbits (simplexTwoRoundProtocol_iso P (n - 1))
    rw [show 2 - 1 = 1 from rfl, pow_one, sub_self, zpow_zero, mul_one] at hle
    have hfac_ge : (k.factorial : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le hkn
    have h1 : 2 < C * (k.factorial : ℝ) := (div_lt_iff₀ hC).mp hk |>.trans_eq (mul_comm _ _)
    have h2 : C * (k.factorial : ℝ) ≤ C * (n.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hfac_ge hC.le
    linarith

/-- **Refutation of Theorem 4 (lower bound)** (`theorem:finalbound_IC`, `main.tex:1014-1026`):
for the iterated collect model `P = .ic` on `(n - 1)`-dimensional complexes `Δ^(n - 1)` (`n > 2`),
the claimed `Ω((n!)^(r - 1) * 2^(n - b))` round lower bound fails at both `(r = 1, b = 1)` and
`(r = 2, b = n)`. -/
theorem refute_theorem_finalbound_IC_lower :
    (¬ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, max 2 N < n →
      (ChromaticComplex.stdSimplex (n - 1)).HasDim (n - 1) →
      (simplexOneRoundProtocol (n - 1)).UsesAtMostBits 1 →
      Nonempty (ProtocolMapIso .ic (simplexOneRoundProtocol (n - 1))
        (ChromaticComplex.stdSimplex (n - 1)) 1) →
      C * ((n.factorial : ℝ) ^ (1 - 1) * (2 : ℝ) ^ ((n : ℤ) - 1)) ≤ (1 : ℝ)) ∧
    (¬ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, max 2 N < n →
      (ChromaticComplex.stdSimplex (n - 1)).HasDim (n - 1) →
      (simplexTwoRoundProtocol (n - 1)).UsesAtMostBits n →
      Nonempty (ProtocolMapIso .ic (simplexTwoRoundProtocol (n - 1))
        (ChromaticComplex.stdSimplex (n - 1)) 2) →
      C * ((n.factorial : ℝ) ^ (2 - 1) * (2 : ℝ) ^ ((n : ℤ) - (n : ℤ))) ≤ (2 : ℝ)) :=
  refute_finalbound_lower_aux .ic

/-- **Refutation of Theorem 5 (lower bound)** (`theorem:finalbound_Snap`, `main.tex:1028-1046`):
for both iterated snapshot models `P ∈ {.ias, .iis}` on `(n - 1)`-dimensional complexes
`Δ^(n - 1)` (`n > 2`), the claimed `Ω((n!)^(r - 1) * 2^(n - b))` round lower bound fails at both
`(r = 1, b = 1)` and `(r = 2, b = n)`. -/
theorem refute_theorem_finalbound_Snap_lower (P : WriteReadPattern)
    (hP : P = .ias ∨ P = .iis) :
    (¬ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, max 2 N < n →
      (ChromaticComplex.stdSimplex (n - 1)).HasDim (n - 1) →
      (simplexOneRoundProtocol (n - 1)).UsesAtMostBits 1 →
      Nonempty (ProtocolMapIso P (simplexOneRoundProtocol (n - 1))
        (ChromaticComplex.stdSimplex (n - 1)) 1) →
      C * ((n.factorial : ℝ) ^ (1 - 1) * (2 : ℝ) ^ ((n : ℤ) - 1)) ≤ (1 : ℝ)) ∧
    (¬ ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, max 2 N < n →
      (ChromaticComplex.stdSimplex (n - 1)).HasDim (n - 1) →
      (simplexTwoRoundProtocol (n - 1)).UsesAtMostBits n →
      Nonempty (ProtocolMapIso P (simplexTwoRoundProtocol (n - 1))
        (ChromaticComplex.stdSimplex (n - 1)) 2) →
      C * ((n.factorial : ℝ) ^ (2 - 1) * (2 : ℝ) ^ ((n : ℤ) - (n : ℤ))) ≤ (2 : ℝ)) := by
  rcases hP with rfl | rfl
  · exact refute_finalbound_lower_aux .ias
  · exact refute_finalbound_lower_aux .iis

/-! ### Non-Vacuity Witnesses -/

/-- Unconditional non-degenerate witness for `theorem_encodings_one_round` and
`simplexOneRoundProtocol_iso` on the `2`-simplex `Δ²`. -/
theorem nonvacuity_necessaryCondition_stdSimplex_two (P : WriteReadPattern) :
    (ChromaticComplex.stdSimplex 2).HasDim 2 ∧
    (simplexOneRoundProtocol 2).UsesAtMostBits 1 ∧
    Nonempty (ProtocolMapIso P (simplexOneRoundProtocol 2) (ChromaticComplex.stdSimplex 2) 1) ∧
    IsVertexDistinguishable (ChromaticComplex.stdSimplex 2)
      ((simplexOneRoundProtocol 2).soloEncode (ChromaticComplex.stdSimplex 2) ⟨0, Nat.zero_lt_one⟩)
      0 := by
  obtain ⟨hiso⟩ := simplexOneRoundProtocol_iso P 2
  refine ⟨ChromaticComplex.stdSimplex_hasDim 2,
    simplexOneRoundProtocol_usesAtMostBits 2 le_rfl, ⟨hiso⟩,
    theorem_encodings_one_round hiso ⟨1, by
      rw [ChromaticComplex.adj_iff_pair_mem, ChromaticComplex.mem_stdSimplex_iff]
      exact ⟨by decide, Finset.insert_nonempty _ _⟩⟩⟩

end Papers.arxiv_2509_13157
