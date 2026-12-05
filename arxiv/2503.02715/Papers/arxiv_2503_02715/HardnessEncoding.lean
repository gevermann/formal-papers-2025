module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Bierwirth, Julia Hütte, Patrick
   Schnider, Bettina Speckmann, "Bounds for k-centers of point sets under
   $L_{\infty}$-bottleneck distance", arXiv:2503.02715, https://arxiv.org/abs/2503.02715.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Papers.arxiv_2503_02715.HardnessDirectOrange

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-Chain Decision Problem and $\mathrm{NP}$ Membership

Defines the finite grid decision problem `ThreeChainInstance` for Theorem 4.4
(`\label{thm:hardness}`, `main.tex:182-184`), its canonical binary bit-string encoding
`encThreeChain`, and the language `threeChainLanguage` of pairwise-satisfiable 3-chain instances
that can be satisfied by a single supermarket chain.

## Main definitions

- `ThreeChainInstance`, `ThreeChainInstance.toRealChains`: finite integer-grid 3-chain instance
  with `numStores` stores per chain and integer threshold `radius`.
- `threeChainRep`, `encThreeChain`: canonical binary encoding into `List Bool`.
- `threeChainLanguage`: set of `ThreeChainInstance`s that are pairwise `radius`-satisfiable and
  jointly `radius`-satisfiable by a single supermarket chain.

## Main results

- `mem_threeChainLanguage_iff`: joint satisfiability implies pairwise satisfiability.
- `threeChainLanguage_inNP`: membership in `Cslib.Complexity.NP encThreeChain` via Lemma 4.1
  (`main.tex:210`) using permutation witnesses `(τ₁, τ₂)`.
-/

public section

namespace Papers.arxiv_2503_02715

open Cslib.Complexity Turing.MultiTapeTM

section InstanceAndEncoding

/-- A finite integer-grid instance of the 3-restaurant-chain supply problem (`main.tex:182-184`):
`3` restaurant chains of `numStores` stores each in `(ℕ × ℕ, L_∞)` at distance threshold `radius`.
-/
structure ThreeChainInstance where
  /-- Number `m` of stores per restaurant chain. -/
  numStores : ℕ
  /-- Integer bottleneck radius `δ` (`(radius : ℝ)` in `(ℝ × ℝ, L_∞)`). -/
  radius : ℕ
  /-- Grid coordinates `(x, y) : ℕ × ℕ` of store `j` of chain `c`. -/
  coords : Fin 3 → Fin numStores → ℕ × ℕ

/-- Embed a `ThreeChainInstance` into `(ℝ × ℝ, L_∞)`. -/
@[expose]
def ThreeChainInstance.toRealChains (I : ThreeChainInstance) :
    Fin 3 → Fin I.numStores → ℝ × ℝ :=
  fun c j ↦ (((I.coords c j).1 : ℝ), ((I.coords c j).2 : ℝ))

/-- Flat list representation of a `ThreeChainInstance`: radius paired with the list of store
triples `(coords 0 j, (coords 1 j, coords 2 j))` for `j = 0, ..., numStores - 1`. -/
def threeChainRep (I : ThreeChainInstance) :
    ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  (I.radius, (List.finRange I.numStores).map fun j ↦
    (I.coords 0 j, I.coords 1 j, I.coords 2 j))

private lemma threeChainRep_injective : Function.Injective threeChainRep := by
  intro I₁ I₂ h
  rcases I₁ with ⟨m₁, r₁, c₁⟩
  rcases I₂ with ⟨m₂, r₂, c₂⟩
  simp only [threeChainRep, Prod.mk.injEq] at h
  rcases h with ⟨hr, hl⟩
  have hm : m₁ = m₂ := by
    have hlen := congrArg List.length hl
    simpa using hlen
  subst hr
  subst hm
  congr 1
  funext c j
  have hj := congrArg (fun l ↦ l[j.1]?) hl
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by simp)] at hj
  simp only [List.getElem_finRange, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
  fin_cases c
  · exact hj.1
  · exact hj.2.1
  · exact hj.2.2

/-- Canonical binary bit-string encoding of `ThreeChainInstance` (`encNat` for radius and
coordinates inside framed pair/list structure). -/
def encThreeChain : ThreeChainInstance ↪ List Bool :=
  ⟨fun I ↦
    encPair encNat
      (encList (encPair (encPair encNat encNat)
        (encPair (encPair encNat encNat) (encPair encNat encNat))))
      (threeChainRep I),
   fun _ _ h ↦ threeChainRep_injective ((encPair _ _).injective h)⟩

/-- The decision language for Theorem 4.4 (`\label{thm:hardness}`, `main.tex:182-184`): 3-chain
instances that are pairwise `radius`-satisfiable and jointly `radius`-satisfiable by a single
supermarket chain. -/
@[expose]
def threeChainLanguage : Set ThreeChainInstance :=
  { I | PairwiseSatisfiable (I.radius : ℝ) I.toRealChains ∧
        SatisfiableByOne (I.radius : ℝ) I.toRealChains }

/-- Joint satisfiability implies pairwise satisfiability automatically. -/
theorem mem_threeChainLanguage_iff (I : ThreeChainInstance) :
    I ∈ threeChainLanguage ↔ SatisfiableByOne (I.radius : ℝ) I.toRealChains := by
  change (PairwiseSatisfiable (I.radius : ℝ) I.toRealChains ∧
      SatisfiableByOne (I.radius : ℝ) I.toRealChains) ↔ _
  exact ⟨fun h ↦ h.2, fun ⟨s, hs⟩ ↦ ⟨fun c₁ c₂ ↦ ⟨s, hs c₁, hs c₂⟩, ⟨s, hs⟩⟩⟩

/-- Computable `L_∞`-distance `≤ 2 * r` test on `ℕ × ℕ`. -/
private def natCloseR (r x₁ y₁ x₂ y₂ : ℕ) : Bool :=
  decide (x₁ ≤ x₂ + 2 * r) && decide (x₂ ≤ x₁ + 2 * r) &&
    decide (y₁ ≤ y₂ + 2 * r) && decide (y₂ ≤ y₁ + 2 * r)

private lemma natCloseR_iff (r x₁ y₁ x₂ y₂ : ℕ) :
    natCloseR r x₁ y₁ x₂ y₂ = true ↔
      dist ((x₁ : ℝ), (y₁ : ℝ)) ((x₂ : ℝ), (y₂ : ℝ)) ≤ 2 * (r : ℝ) := by
  rw [natCloseR, dist_plane_le_iff, abs_le, abs_le]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have h1' : (x₁ : ℝ) ≤ (x₂ : ℝ) + 2 * (r : ℝ) := by exact_mod_cast h1
    have h2' : (x₂ : ℝ) ≤ (x₁ : ℝ) + 2 * (r : ℝ) := by exact_mod_cast h2
    have h3' : (y₁ : ℝ) ≤ (y₂ : ℝ) + 2 * (r : ℝ) := by exact_mod_cast h3
    have h4' : (y₂ : ℝ) ≤ (y₁ : ℝ) + 2 * (r : ℝ) := by exact_mod_cast h4
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have h1' : (x₁ : ℝ) ≤ ((x₂ + 2 * r : ℕ) : ℝ) := by push_cast; linarith
    have h2' : (x₂ : ℝ) ≤ ((x₁ + 2 * r : ℕ) : ℝ) := by push_cast; linarith
    have h3' : (y₁ : ℝ) ≤ ((y₂ + 2 * r : ℕ) : ℝ) := by push_cast; linarith
    have h4' : (y₂ : ℝ) ≤ ((y₁ + 2 * r : ℕ) : ℝ) := by push_cast; linarith
    exact ⟨⟨⟨Nat.cast_le.mp h1', Nat.cast_le.mp h2'⟩, Nat.cast_le.mp h3'⟩, Nat.cast_le.mp h4'⟩

private def findPreimageAux {m : ℕ} (f : Fin m → Fin m) (y : Fin m) :
    (k : ℕ) → k ≤ m → Option (Fin m)
  | 0, _ => none
  | k + 1, hk =>
    if f ⟨k, by omega⟩ = y then some ⟨k, by omega⟩
    else findPreimageAux f y k (by omega)

private lemma findPreimageAux_mem {m : ℕ} {f : Fin m → Fin m} (hf : Function.Injective f)
    (x : Fin m) :
    ∀ (k : ℕ) (hk : k ≤ m), x.1 < k → findPreimageAux f (f x) k hk = some x := by
  intro k
  induction k with
  | zero => intro _ hx; omega
  | succ k ih =>
    intro hk hx
    dsimp only [findPreimageAux]
    split_ifs with heq
    · congr 1; exact hf heq
    · have hne : x.1 ≠ k := fun h ↦ heq (by congr 1; exact Fin.ext h.symm)
      exact ih (by omega) (by omega)

/-- **$\mathrm{NP}$ membership for Theorem 4.4** (`main.tex:210`): `threeChainLanguage` lies in
`Cslib.Complexity.NP encThreeChain`, verified via Lemma 4.1's colorful-clique permutation witness
`(τ₁, τ₂)`. -/
theorem threeChainLanguage_inNP :
    threeChainLanguage ∈ Cslib.Complexity.NP encThreeChain := by
  let encPt : (ℕ × ℕ) ↪ List Bool := encPair encNat encNat
  let encTriple : ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) ↪ List Bool :=
    encPair encPt (encPair encPt encPt)
  let encRep : (ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) ↪ List Bool :=
    encPair encNat (encList encTriple)
  let encW : List (ℕ × ℕ) ↪ List Bool := encList (encPair encUnary encUnary)
  let D : Decoder encW := Decoder.list (Decoder.pair Decoder.unary Decoder.unary)
  let defTriple : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) := ((0, 0), (0, 0), (0, 0))
  let stores (I : ThreeChainInstance) : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
    (threeChainRep I).2
  let p1 (w : List (ℕ × ℕ)) (j : ℕ) : ℕ := (w.getD j (0, 0)).1
  let p2 (w : List (ℕ × ℕ)) (j : ℕ) : ℕ := (w.getD j (0, 0)).2
  let pt0 (I : ThreeChainInstance) (j : ℕ) : ℕ × ℕ := ((stores I).getD j defTriple).1
  let pt1 (I : ThreeChainInstance) (j : ℕ) : ℕ × ℕ := ((stores I).getD j defTriple).2.1
  let pt2 (I : ThreeChainInstance) (j : ℕ) : ℕ × ℕ := ((stores I).getD j defTriple).2.2
  let check (p : ThreeChainInstance × List (ℕ × ℕ)) : Bool :=
    let m := p.1.numStores
    let r := p.1.radius
    ((List.range m).all fun j ↦ decide (p1 p.2 j < m) && decide (p2 p.2 j < m)) &&
    ((List.range m).all fun y ↦ (List.range m).any fun j ↦ decide (p1 p.2 j = y)) &&
    ((List.range m).all fun y ↦ (List.range m).any fun j ↦ decide (p2 p.2 j = y)) &&
    ((List.range m).all fun i ↦ (List.range m).all fun j ↦
      (!decide (p1 p.2 i = p1 p.2 j) || decide (i = j)) &&
      (!decide (p2 p.2 i = p2 p.2 j) || decide (i = j))) &&
    ((List.range m).all fun j ↦
      let q0 := pt0 p.1 j
      let q1 := pt1 p.1 (p1 p.2 j)
      let q2 := pt2 p.1 (p2 p.2 j)
      natCloseR r q0.1 q0.2 q1.1 q1.2 &&
      natCloseR r q0.1 q0.2 q2.1 q2.2 &&
      natCloseR r q1.1 q1.2 q2.1 q2.2)
  have hpt_eq : ∀ (I : ThreeChainInstance) (j : Fin I.numStores),
      pt0 I j.1 = I.coords 0 j ∧ pt1 I j.1 = I.coords 1 j ∧ pt2 I j.1 = I.coords 2 j := by
    intro I j
    have hget : (stores I).getD j.1 defTriple = (I.coords 0 j, I.coords 1 j, I.coords 2 j) := by
      simp [stores, threeChainRep, List.getD_eq_getElem?_getD, j.2]
    exact ⟨by dsimp only [pt0]; rw [hget], by dsimp only [pt1]; rw [hget],
      by dsimp only [pt2]; rw [hget]⟩
  have hcheck_poly : ComputableInPolyTime check (encPair encThreeChain encW) encBool := by
    let enc := encPair encThreeChain encW
    let enc1 := encPair enc encUnary
    let enc2 := encPair enc1 encUnary
    have hrepI : ComputableInPolyTime threeChainRep encThreeChain encRep :=
      ComputableInPolyTime.of_eq fun _ ↦ rfl
    have hradI : ComputableInPolyTime (fun I : ThreeChainInstance ↦ I.radius)
        encThreeChain encNat :=
      (ComputableInPolyTime.fst encNat (encList encTriple)).comp hrepI
    have hstI : ComputableInPolyTime stores encThreeChain (encList encTriple) :=
      (ComputableInPolyTime.snd encNat (encList encTriple)).comp hrepI
    have hmI : ComputableInPolyTime (fun I : ThreeChainInstance ↦ I.numStores)
        encThreeChain encUnary :=
      ((ComputableInPolyTime.length_list encTriple).comp hstI).of_enc_eq fun I ↦ by
        simp [stores, threeChainRep]
    have hm : ComputableInPolyTime (fun p : ThreeChainInstance × List (ℕ × ℕ) ↦ p.1.numStores)
        enc encUnary :=
      hmI.comp (ComputableInPolyTime.fst encThreeChain encW)
    have hr : ComputableInPolyTime (fun p : ThreeChainInstance × List (ℕ × ℕ) ↦ p.1.radius)
        enc encNat :=
      hradI.comp (ComputableInPolyTime.fst encThreeChain encW)
    have hst : ComputableInPolyTime (fun p : ThreeChainInstance × List (ℕ × ℕ) ↦ stores p.1)
        enc (encList encTriple) :=
      hstI.comp (ComputableInPolyTime.fst encThreeChain encW)
    have hw : ComputableInPolyTime (fun p : ThreeChainInstance × List (ℕ × ℕ) ↦ p.2)
        enc encW :=
      ComputableInPolyTime.snd encThreeChain encW
    have hp1_1 : ComputableInPolyTime
        (fun q : (ThreeChainInstance × List (ℕ × ℕ)) × ℕ ↦ p1 q.1.2 q.2) enc1 encUnary :=
      (ComputableInPolyTime.listGetDWithInput (hw.comp (ComputableInPolyTime.fst enc encUnary))
        (ComputableInPolyTime.snd enc encUnary) (0, 0)).fst'
    have hp2_1 : ComputableInPolyTime
        (fun q : (ThreeChainInstance × List (ℕ × ℕ)) × ℕ ↦ p2 q.1.2 q.2) enc1 encUnary :=
      (ComputableInPolyTime.listGetDWithInput (hw.comp (ComputableInPolyTime.fst enc encUnary))
        (ComputableInPolyTime.snd enc encUnary) (0, 0)).snd'
    have hm1 : ComputableInPolyTime
        (fun q : (ThreeChainInstance × List (ℕ × ℕ)) × ℕ ↦ q.1.1.numStores) enc1 encUnary :=
      hm.comp (ComputableInPolyTime.fst enc encUnary)
    have hbounds : ComputableInPolyTime
        (fun p : ThreeChainInstance × List (ℕ × ℕ) ↦
          (List.range p.1.numStores).all fun j ↦
            decide (p1 p.2 j < p.1.numStores) && decide (p2 p.2 j < p.1.numStores))
        enc encBool :=
      ComputableInPolyTime.allWith
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_lt' hp1_1 hm1)
          (ComputableInPolyTime.unary_lt' hp2_1 hm1))
        ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hm)
    have hw2 : ComputableInPolyTime
        (fun q : ((ThreeChainInstance × List (ℕ × ℕ)) × ℕ) × ℕ ↦ q.1.1.2) enc2 encW :=
      hw.comp ((ComputableInPolyTime.fst enc encUnary).comp
        (ComputableInPolyTime.fst enc1 encUnary))
    have hp1_2j : ComputableInPolyTime
        (fun q : ((ThreeChainInstance × List (ℕ × ℕ)) × ℕ) × ℕ ↦ p1 q.1.1.2 q.2) enc2 encUnary :=
      (ComputableInPolyTime.listGetDWithInput hw2
        (ComputableInPolyTime.snd enc1 encUnary) (0, 0)).fst'
    have hp2_2j : ComputableInPolyTime
        (fun q : ((ThreeChainInstance × List (ℕ × ℕ)) × ℕ) × ℕ ↦ p2 q.1.1.2 q.2) enc2 encUnary :=
      (ComputableInPolyTime.listGetDWithInput hw2
        (ComputableInPolyTime.snd enc1 encUnary) (0, 0)).snd'
    have hp1_2i : ComputableInPolyTime
        (fun q : ((ThreeChainInstance × List (ℕ × ℕ)) × ℕ) × ℕ ↦ p1 q.1.1.2 q.1.2)
        enc2 encUnary :=
      hp1_1.comp (ComputableInPolyTime.fst enc1 encUnary)
    have hp2_2i : ComputableInPolyTime
        (fun q : ((ThreeChainInstance × List (ℕ × ℕ)) × ℕ) × ℕ ↦ p2 q.1.1.2 q.1.2)
        enc2 encUnary :=
      hp2_1.comp (ComputableInPolyTime.fst enc1 encUnary)
    have hi2 : ComputableInPolyTime
        (fun q : ((ThreeChainInstance × List (ℕ × ℕ)) × ℕ) × ℕ ↦ q.1.2) enc2 encUnary :=
      (ComputableInPolyTime.snd enc encUnary).comp (ComputableInPolyTime.fst enc1 encUnary)
    have hj2 : ComputableInPolyTime
        (fun q : ((ThreeChainInstance × List (ℕ × ℕ)) × ℕ) × ℕ ↦ q.2) enc2 encUnary :=
      ComputableInPolyTime.snd enc1 encUnary
    have hsurj1 : ComputableInPolyTime
        (fun p : ThreeChainInstance × List (ℕ × ℕ) ↦
          (List.range p.1.numStores).all fun y ↦
            (List.range p.1.numStores).any fun j ↦ decide (p1 p.2 j = y))
        enc encBool :=
      ComputableInPolyTime.allWith
        (ComputableInPolyTime.anyWith
          (ComputableInPolyTime.unary_eq' hp1_2j hi2)
          ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hm1))
        ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hm)
    have hsurj2 : ComputableInPolyTime
        (fun p : ThreeChainInstance × List (ℕ × ℕ) ↦
          (List.range p.1.numStores).all fun y ↦
            (List.range p.1.numStores).any fun j ↦ decide (p2 p.2 j = y))
        enc encBool :=
      ComputableInPolyTime.allWith
        (ComputableInPolyTime.anyWith
          (ComputableInPolyTime.unary_eq' hp2_2j hi2)
          ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hm1))
        ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hm)
    have hinj : ComputableInPolyTime
        (fun p : ThreeChainInstance × List (ℕ × ℕ) ↦
          (List.range p.1.numStores).all fun i ↦ (List.range p.1.numStores).all fun j ↦
            (!decide (p1 p.2 i = p1 p.2 j) || decide (i = j)) &&
            (!decide (p2 p.2 i = p2 p.2 j) || decide (i = j)))
        enc encBool :=
      ComputableInPolyTime.allWith
        (ComputableInPolyTime.allWith
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_or'
              (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_eq' hp1_2i hp1_2j))
              (ComputableInPolyTime.unary_eq' hi2 hj2))
            (ComputableInPolyTime.bool_or'
              (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_eq' hp2_2i hp2_2j))
              (ComputableInPolyTime.unary_eq' hi2 hj2)))
          ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hm1))
        ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hm)
    have hst1 : ComputableInPolyTime
        (fun q : (ThreeChainInstance × List (ℕ × ℕ)) × ℕ ↦ stores q.1.1)
        enc1 (encList encTriple) :=
      hst.comp (ComputableInPolyTime.fst enc encUnary)
    have hq0 : ComputableInPolyTime
        (fun q : (ThreeChainInstance × List (ℕ × ℕ)) × ℕ ↦ pt0 q.1.1 q.2) enc1 encPt :=
      (ComputableInPolyTime.listGetDWithInput hst1
        (ComputableInPolyTime.snd enc encUnary) defTriple).fst'
    have hq1 : ComputableInPolyTime
        (fun q : (ThreeChainInstance × List (ℕ × ℕ)) × ℕ ↦ pt1 q.1.1 (p1 q.1.2 q.2))
        enc1 encPt :=
      (ComputableInPolyTime.listGetDWithInput hst1 hp1_1 defTriple).snd'.fst'
    have hq2 : ComputableInPolyTime
        (fun q : (ThreeChainInstance × List (ℕ × ℕ)) × ℕ ↦ pt2 q.1.1 (p2 q.1.2 q.2))
        enc1 encPt :=
      (ComputableInPolyTime.listGetDWithInput hst1 hp2_1 defTriple).snd'.snd'
    have h2r1 : ComputableInPolyTime
        (fun q : (ThreeChainInstance × List (ℕ × ℕ)) × ℕ ↦ 2 * q.1.1.radius) enc1 encNat :=
      ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
        (hr.comp (ComputableInPolyTime.fst enc encUnary))
    have polyClose {fa fb : ((ThreeChainInstance × List (ℕ × ℕ)) × ℕ) → ℕ × ℕ}
        (ha : ComputableInPolyTime fa enc1 encPt) (hb : ComputableInPolyTime fb enc1 encPt) :
        ComputableInPolyTime
          (fun q ↦ natCloseR q.1.1.radius (fa q).1 (fa q).2 (fb q).1 (fb q).2) enc1 encBool :=
      ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.binary_le' ha.fst'
              (ComputableInPolyTime.binary_add' hb.fst' h2r1))
            (ComputableInPolyTime.binary_le' hb.fst'
              (ComputableInPolyTime.binary_add' ha.fst' h2r1)))
          (ComputableInPolyTime.binary_le' ha.snd'
            (ComputableInPolyTime.binary_add' hb.snd' h2r1)))
        (ComputableInPolyTime.binary_le' hb.snd'
          (ComputableInPolyTime.binary_add' ha.snd' h2r1))
    have hcliques : ComputableInPolyTime
        (fun p : ThreeChainInstance × List (ℕ × ℕ) ↦
          (List.range p.1.numStores).all fun j ↦
            let q0 := pt0 p.1 j
            let q1 := pt1 p.1 (p1 p.2 j)
            let q2 := pt2 p.1 (p2 p.2 j)
            natCloseR p.1.radius q0.1 q0.2 q1.1 q1.2 &&
            natCloseR p.1.radius q0.1 q0.2 q2.1 q2.2 &&
            natCloseR p.1.radius q1.1 q1.2 q2.1 q2.2)
        enc encBool :=
      ComputableInPolyTime.allWith
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' (polyClose hq0 hq1) (polyClose hq0 hq2))
          (polyClose hq1 hq2))
        ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hm)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' hbounds hsurj1) hsurj2) hinj) hcliques
  refine Cslib.Complexity.mem_NP_of_check (p := Polynomial.C 6 * Polynomial.X ^ 2 +
      Polynomial.C 3 * Polynomial.X) D hcheck_poly ?_ ?_
  · intro I w hVw
    rw [mem_threeChainLanguage_iff,
      satisfiableByOne_iff_hasColorfulCliquePartition (Nat.cast_nonneg I.radius),
      hasColorfulCliquePartition_iff_exists_perm]
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
      decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hVw
    rcases hVw with ⟨⟨⟨⟨hbds, hs1⟩, hs2⟩, hinj⟩, hcl⟩
    let f₁ : Fin I.numStores → Fin I.numStores := fun j ↦ ⟨p1 w j.1, (hbds j.1 j.2).1⟩
    let f₂ : Fin I.numStores → Fin I.numStores := fun j ↦ ⟨p2 w j.1, (hbds j.1 j.2).2⟩
    have hf1_inj : Function.Injective f₁ := fun i j hij ↦ by
      rcases (hinj i.1 i.2 j.1 j.2).1 with hne | heq
      · exact absurd (congrArg Fin.val hij) hne
      · exact Fin.ext heq
    have hf2_inj : Function.Injective f₂ := fun i j hij ↦ by
      rcases (hinj i.1 i.2 j.1 j.2).2 with hne | heq
      · exact absurd (congrArg Fin.val hij) hne
      · exact Fin.ext heq
    let τ₁ : Equiv.Perm (Fin I.numStores) :=
      { toFun := f₁
        invFun := fun y ↦
          match findPreimageAux f₁ y I.numStores le_rfl with | some x => x | none => y
        left_inv := fun x ↦ by dsimp only; rw [findPreimageAux_mem hf1_inj x _ le_rfl x.2]
        right_inv := fun y ↦ by
          dsimp only
          obtain ⟨x, hx, hxy⟩ := hs1 y.1 y.2
          have hfx : f₁ ⟨x, hx⟩ = y := Fin.ext hxy
          rw [← hfx, findPreimageAux_mem hf1_inj ⟨x, hx⟩ _ le_rfl hx] }
    let τ₂ : Equiv.Perm (Fin I.numStores) :=
      { toFun := f₂
        invFun := fun y ↦
          match findPreimageAux f₂ y I.numStores le_rfl with | some x => x | none => y
        left_inv := fun x ↦ by dsimp only; rw [findPreimageAux_mem hf2_inj x _ le_rfl x.2]
        right_inv := fun y ↦ by
          dsimp only
          obtain ⟨x, hx, hxy⟩ := hs2 y.1 y.2
          have hfx : f₂ ⟨x, hx⟩ = y := Fin.ext hxy
          rw [← hfx, findPreimageAux_mem hf2_inj ⟨x, hx⟩ _ le_rfl hx] }
    let σ : Fin 3 → Equiv.Perm (Fin I.numStores) := fun c ↦
      match c.1 with | 0 => Equiv.refl _ | 1 => τ₁ | _ => τ₂
    refine ⟨σ, fun j c₁ c₂ hne ↦ ⟨hne, ?_⟩⟩
    have hcj := hcl j.1 j.2
    have h0 := (hpt_eq I j).1
    have h1 := (hpt_eq I (τ₁ j)).2.1
    have h2 := (hpt_eq I (τ₂ j)).2.2
    have hd01 : dist (I.toRealChains 0 j) (I.toRealChains 1 (τ₁ j)) ≤ 2 * (I.radius : ℝ) := by
      have h := hcj.1.1
      change natCloseR I.radius (pt0 I j.1).1 (pt0 I j.1).2
        (pt1 I (τ₁ j).1).1 (pt1 I (τ₁ j).1).2 = true at h
      rw [h0, h1, natCloseR_iff] at h; exact h
    have hd02 : dist (I.toRealChains 0 j) (I.toRealChains 2 (τ₂ j)) ≤ 2 * (I.radius : ℝ) := by
      have h := hcj.1.2
      change natCloseR I.radius (pt0 I j.1).1 (pt0 I j.1).2
        (pt2 I (τ₂ j).1).1 (pt2 I (τ₂ j).1).2 = true at h
      rw [h0, h2, natCloseR_iff] at h; exact h
    have hd12 : dist (I.toRealChains 1 (τ₁ j)) (I.toRealChains 2 (τ₂ j)) ≤
        2 * (I.radius : ℝ) := by
      have h := hcj.2
      change natCloseR I.radius (pt1 I (τ₁ j).1).1 (pt1 I (τ₁ j).1).2
        (pt2 I (τ₂ j).1).1 (pt2 I (τ₂ j).1).2 = true at h
      rw [h1, h2, natCloseR_iff] at h; exact h
    fin_cases c₁ <;> fin_cases c₂
    · exact absurd rfl hne
    · exact hd01
    · exact hd02
    · rw [dist_comm]; exact hd01
    · exact absurd rfl hne
    · exact hd12
    · rw [dist_comm]; exact hd02
    · rw [dist_comm]; exact hd12
    · exact absurd rfl hne
  · intro I hmem
    rw [mem_threeChainLanguage_iff,
      satisfiableByOne_iff_hasColorfulCliquePartition (Nat.cast_nonneg I.radius),
      hasColorfulCliquePartition_iff_exists_perm] at hmem
    obtain ⟨σ, hσ⟩ := hmem
    let τ₁ : Equiv.Perm (Fin I.numStores) := (σ 0).symm.trans (σ 1)
    let τ₂ : Equiv.Perm (Fin I.numStores) := (σ 0).symm.trans (σ 2)
    let w : List (ℕ × ℕ) := (List.finRange I.numStores).map fun j ↦ ((τ₁ j).1, (τ₂ j).1)
    have hp1_eq : ∀ j : Fin I.numStores, p1 w j.1 = (τ₁ j).1 := fun j ↦ by
      simp [p1, w, List.getD_eq_getElem?_getD, j.2]
    have hp2_eq : ∀ j : Fin I.numStores, p2 w j.1 = (τ₂ j).1 := fun j ↦ by
      simp [p2, w, List.getD_eq_getElem?_getD, j.2]
    have hm_le_enc : I.numStores ≤ (encThreeChain I).length := by
      have h1 : I.numStores = (threeChainRep I).2.length := by simp [threeChainRep]
      have h2 : (threeChainRep I).2.length ≤
          (encList encTriple (threeChainRep I).2).length :=
        SizedListEncoding.length_le (encA := encTriple) (encL := encList encTriple) _
      have h3 : (encList encTriple (threeChainRep I).2).length ≤ (encThreeChain I).length :=
        length_le_encPair_right encNat (encList encTriple) (threeChainRep I)
      omega
    have hw_len : (encW w).length ≤
        (Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X).eval
          (encThreeChain I).length := by
      have helem : ∀ ab ∈ w, (encPair encUnary encUnary ab).length ≤ 3 * I.numStores := by
        intro ab hab
        simp only [w, List.mem_map, List.mem_finRange, true_and] at hab
        obtain ⟨j, rfl⟩ := hab
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        have h1 : (τ₁ j).1 < I.numStores := (τ₁ j).2
        have h2 : (τ₂ j).1 < I.numStores := (τ₂ j).2
        omega
      have hlist := length_encList_le (encPair encUnary encUnary) w helem
      have hwlen : w.length = I.numStores := by simp [w]
      rw [hwlen] at hlist
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      nlinarith
    refine ⟨w, ?_, hw_len⟩
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
      decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨fun j hj ↦ ⟨by rw [hp1_eq ⟨j, hj⟩]; exact (τ₁ ⟨j, hj⟩).2,
        by rw [hp2_eq ⟨j, hj⟩]; exact (τ₂ ⟨j, hj⟩).2⟩,
      fun y hy ↦ ⟨(τ₁.symm ⟨y, hy⟩).1, (τ₁.symm ⟨y, hy⟩).2, by
        rw [hp1_eq (τ₁.symm ⟨y, hy⟩)]; simp⟩⟩,
      fun y hy ↦ ⟨(τ₂.symm ⟨y, hy⟩).1, (τ₂.symm ⟨y, hy⟩).2, by
        rw [hp2_eq (τ₂.symm ⟨y, hy⟩)]; simp⟩⟩,
      fun i hi j hj ↦ ⟨by
        by_cases heq : i = j
        · exact Or.inr heq
        · left; rw [hp1_eq ⟨i, hi⟩, hp1_eq ⟨j, hj⟩]
          intro h; exact heq (congrArg Fin.val (τ₁.injective (Fin.ext h))),
      by
        by_cases heq : i = j
        · exact Or.inr heq
        · left; rw [hp2_eq ⟨i, hi⟩, hp2_eq ⟨j, hj⟩]
          intro h; exact heq (congrArg Fin.val (τ₂.injective (Fin.ext h)))⟩⟩,
      fun j hj ↦ ?_⟩
    let jF : Fin I.numStores := ⟨j, hj⟩
    let q : Fin I.numStores := (σ 0).symm jF
    have h0q : σ 0 q = jF := (σ 0).apply_symm_apply jF
    have h1q : σ 1 q = τ₁ jF := rfl
    have h2q : σ 2 q = τ₂ jF := rfl
    rw [hp1_eq jF, hp2_eq jF]
    have h0 := (hpt_eq I jF).1
    have h1 := (hpt_eq I (τ₁ jF)).2.1
    have h2 := (hpt_eq I (τ₂ jF)).2.2
    have hd01 : dist (I.toRealChains 0 jF) (I.toRealChains 1 (τ₁ jF)) ≤ 2 * (I.radius : ℝ) := by
      have := (hσ q 0 1 (by decide)).2; rwa [h0q, h1q] at this
    have hd02 : dist (I.toRealChains 0 jF) (I.toRealChains 2 (τ₂ jF)) ≤ 2 * (I.radius : ℝ) := by
      have := (hσ q 0 2 (by decide)).2; rwa [h0q, h2q] at this
    have hd12 : dist (I.toRealChains 1 (τ₁ jF)) (I.toRealChains 2 (τ₂ jF)) ≤
        2 * (I.radius : ℝ) := by
      have := (hσ q 1 2 (by decide)).2; rwa [h1q, h2q] at this
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h0, h1, natCloseR_iff]; exact hd01
    · rw [h0, h2, natCloseR_iff]; exact hd02
    · rw [h1, h2, natCloseR_iff]; exact hd12

/-- Coordinate projection equation for `ThreeChainInstance.toRealChains`. -/
theorem ThreeChainInstance.toRealChains_eq (I : ThreeChainInstance) (c : Fin 3)
    (j : Fin I.numStores) :
    I.toRealChains c j = (((I.coords c j).1 : ℝ), ((I.coords c j).2 : ℝ)) := rfl

/-- Explicit expansion of `threeChainRep`. -/
theorem threeChainRep_eq (I : ThreeChainInstance) :
    threeChainRep I =
      (I.radius, (List.finRange I.numStores).map fun j ↦
        (I.coords 0 j, I.coords 1 j, I.coords 2 j)) := by rfl

/-- Explicit encoding formula for `encThreeChain`. -/
theorem encThreeChain_apply (I : ThreeChainInstance) :
    encThreeChain I =
      encPair encNat
        (encList (encPair (encPair encNat encNat)
          (encPair (encPair encNat encNat) (encPair encNat encNat))))
        (threeChainRep I) := by rfl

end InstanceAndEncoding

end Papers.arxiv_2503_02715
