module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Hypergraph.Triadic.Basic
public import TauCeti.Combinatorics.Hypergraph.Triadic.Placement
public import TauCeti.Combinatorics.Hypergraph.Triadic.SparseCounting
import Papers.arxiv_2503_17114.TriadicRegularity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Hypergraph.PairColor.Counting
import TauCeti.Combinatorics.Hypergraph.PairColor.Density

/-!
# Local Counting Lemma for `K₄⁽³⁾` along Regular Triadic Routes

This module proves the local counting lower bound `k4_placedInducedCopyCount_lower` for a
transversal, dense, lower-regular, and rank-`r` top-regular `K₄⁽³⁾` route inside a triadic
complex, using omitted-vertex slice subpolyads, 5-vertex pair-color counting, and telescoping over
the four faces of `K₄⁽³⁾`, strictly under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_17114

open Finset Function TauCeti

/-- Canonical `K₄⁽³⁾` pattern on `Fin 4` (all four triples colored `true`), with `k = 4`
definitionally exposed. -/
@[expose]
def k4Pattern : FiniteColored3Pattern Bool where
  k := 4
  graph := Colored3Graph.const true

/-- Every triple in `k4Pattern` has color `true`. -/
theorem k4Pattern_tripleColor (i j l : Fin k4Pattern.k) (hij : i < j) (hjl : j < l) :
    k4Pattern.tripleColor i j l hij hjl = true := by
  rw [FiniteColored3Pattern.tripleColor_def]
  exact Colored3Graph.color_const true _

/-- `k4Pattern` equals `FiniteColored3Pattern.const 4 true`. -/
theorem k4Pattern_eq_const : k4Pattern = FiniteColored3Pattern.const 4 true := by
  have hk : (FiniteColored3Pattern.const 4 true).k = 4 := FiniteColored3Pattern.k_const 4 true
  have hg : (FiniteColored3Pattern.const 4 true).graph = Colored3Graph.const true :=
    FiniteColored3Pattern.graph_const 4 true
  cases h : FiniteColored3Pattern.const 4 true with
  | mk k g =>
    rw [h] at hk hg
    dsimp only at hk hg
    subst hk
    exact congrArg (FiniteColored3Pattern.mk 4) hg.symm

private abbrev K4Tri := {t : Fin 4 × Fin 4 × Fin 4 // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

private def k4TopHolds {V : Type*} (H : Colored3Graph Bool V) (g : Fin 4 → V) (t : K4Tri) : Prop :=
  ∃ hg : Injective ![g t.1.1, g t.1.2.1, g t.1.2.2],
    H.color (Set.powersetCard.ofFinEmb 3 V ⟨![g t.1.1, g t.1.2.1, g t.1.2.2], hg⟩) = true

private def k4RouteHolds {V : Type*} [Fintype V] [DecidableEq V]
    {C : TriadicComplex3 V} {φ : PatternPlacement3 C k4Pattern}
    (H : Colored3Graph Bool V) (ψ : PairColorPlacement3 φ) (s : Finset K4Tri)
    (g : Fin 4 → V) : Prop :=
  (∀ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
    C.skeleton.pairColors.colorOfPair (g p.1.1) (g p.1.2) = some (ψ.pairColor p)) ∧
  ∀ t ∈ s, k4TopHolds H g t

private noncomputable def k4Count {V : Type*} [Fintype V] [DecidableEq V]
    {C : TriadicComplex3 V} {φ : PatternPlacement3 C k4Pattern}
    (H : Colored3Graph Bool V) (ψ : PairColorPlacement3 φ) (s : Finset K4Tri) : ℝ := by
  classical
  exact (#{g ∈ Fintype.piFinset φ.vertexCell | k4RouteHolds H ψ s g} : ℝ)

private def k4Omitted (t : K4Tri) : Fin 4 :=
  match t with
  | ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), hab, hbc⟩ =>
    ⟨6 - a - b - c, by
      simp only [Fin.lt_def] at hab hbc
      omega⟩

private lemma k4Omitted_ne (t : K4Tri) :
    k4Omitted t ≠ t.1.1 ∧ k4Omitted t ≠ t.1.2.1 ∧ k4Omitted t ≠ t.1.2.2 := by
  rcases t with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, hab, hbc⟩
  simp only [Fin.lt_def, k4Omitted, ne_eq, Fin.mk.injEq] at hab hbc ⊢
  omega

private lemma k4Omitted_cover (t : K4Tri) (i : Fin 4) :
    i = t.1.1 ∨ i = t.1.2.1 ∨ i = t.1.2.2 ∨ i = k4Omitted t := by
  rcases t with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, hab, hbc⟩
  rcases i with ⟨iv, hiv⟩
  simp only [Fin.lt_def, k4Omitted, Fin.mk.injEq] at hab hbc ⊢
  omega

private lemma k4Omitted_cases (t : K4Tri) :
    (t.1.1 = 0 ∧ t.1.2.1 = 1 ∧ t.1.2.2 = 2 ∧ k4Omitted t = 3) ∨
    (t.1.1 = 0 ∧ t.1.2.1 = 1 ∧ t.1.2.2 = 3 ∧ k4Omitted t = 2) ∨
    (t.1.1 = 0 ∧ t.1.2.1 = 2 ∧ t.1.2.2 = 3 ∧ k4Omitted t = 1) ∨
    (t.1.1 = 1 ∧ t.1.2.1 = 2 ∧ t.1.2.2 = 3 ∧ k4Omitted t = 0) := by
  rcases t with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, hab, hbc⟩
  simp only [Fin.lt_def, k4Omitted, Fin.ext_iff] at hab hbc ⊢
  omega

private def k4Put {V : Type*} (t : K4Tri) (v : V) (w : Fin 3 → V) : Fin 4 → V :=
  update (update (update (fun _ => v) t.1.1 (w 0)) t.1.2.1 (w 1)) t.1.2.2 (w 2)

private lemma k4Put_0 {V : Type*} (t : K4Tri) (v : V) (w : Fin 3 → V) :
    k4Put t v w t.1.1 = w 0 := by
  simp [k4Put, t.2.1.ne, (t.2.1.trans t.2.2).ne]

private lemma k4Put_1 {V : Type*} (t : K4Tri) (v : V) (w : Fin 3 → V) :
    k4Put t v w t.1.2.1 = w 1 := by
  simp [k4Put, t.2.2.ne]

private lemma k4Put_2 {V : Type*} (t : K4Tri) (v : V) (w : Fin 3 → V) :
    k4Put t v w t.1.2.2 = w 2 := by
  simp [k4Put]

private lemma k4Put_m {V : Type*} (t : K4Tri) (v : V) (w : Fin 3 → V) :
    k4Put t v w (k4Omitted t) = v := by
  obtain ⟨hm0, hm1, hm2⟩ := k4Omitted_ne t
  simp [k4Put, hm0, hm1, hm2]

private noncomputable def k4SliceSubpolyad {V : Type*} [Fintype V] [DecidableEq V]
    {C : TriadicComplex3 V} {φ : PatternPlacement3 C k4Pattern}
    (H : Colored3Graph Bool V) (ψ : PairColorPlacement3 φ)
    (s : Finset K4Tri) (t : K4Tri) (v : V) :
    Subpolyad3 (ψ.polyad t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2) := by
  classical
  let m := k4Omitted t
  let pairOK (a : Fin 4) (u : V) : Prop :=
    ∀ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
      (p.1.1 = a ∧ p.1.2 = m → C.skeleton.pairColors.colorOfPair u v = some (ψ.pairColor p)) ∧
      (p.1.1 = m ∧ p.1.2 = a → C.skeleton.pairColors.colorOfPair v u = some (ψ.pairColor p))
  let triOK (a b : Fin 4) (u₁ u₂ : V) : Prop :=
    ∀ u ∈ s, (u.1.1 = a ∨ u.1.1 = b ∨ u.1.1 = m) →
      (u.1.2.1 = a ∨ u.1.2.1 = b ∨ u.1.2.1 = m) →
      (u.1.2.2 = a ∨ u.1.2.2 = b ∨ u.1.2.2 = m) →
      k4TopHolds H (update (update (fun _ => v) a u₁) b u₂) u
  let P := ψ.polyad t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2
  exact
    { pair₀₁ := P.pairSupport₀₁.filter fun q =>
        pairOK t.1.1 q.1.1 ∧ pairOK t.1.2.1 q.1.2 ∧ triOK t.1.1 t.1.2.1 q.1.1 q.1.2
      pair₀₂ := P.pairSupport₀₂.filter fun q =>
        pairOK t.1.1 q.1.1 ∧ pairOK t.1.2.2 q.1.2 ∧ triOK t.1.1 t.1.2.2 q.1.1 q.1.2
      pair₁₂ := P.pairSupport₁₂.filter fun q =>
        pairOK t.1.2.1 q.1.1 ∧ pairOK t.1.2.2 q.1.2 ∧ triOK t.1.2.1 t.1.2.2 q.1.1 q.1.2
      pair₀₁_sub := filter_subset _ _
      pair₀₂_sub := filter_subset _ _
      pair₁₂_sub := filter_subset _ _ }

private lemma k4SliceSubpolyad_mem_support {V : Type*} [Fintype V] [DecidableEq V]
    {C : TriadicComplex3 V} {φ : PatternPlacement3 C k4Pattern}
    (H : Colored3Graph Bool V) (ψ : PairColorPlacement3 φ)
    {s : Finset K4Tri} {t : K4Tri} (ht : t ∉ s)
    {v : V} (hv : v ∈ φ.vertexCell (k4Omitted t))
    (w : {w : Fin 3 → V // Injective w}) :
    w ∈ (k4SliceSubpolyad H ψ s t v).support ↔
      (∀ i, k4Put t v w.1 i ∈ φ.vertexCell i) ∧ k4RouteHolds H ψ s (k4Put t v w.1) := by
  classical
  let m := k4Omitted t
  obtain ⟨hm0, hm1, hm2⟩ := k4Omitted_ne t
  let P := ψ.polyad t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2
  have hP_c0 : P.c₀ = φ.vertexCell t.1.1 := PairColorPlacement3.polyad_c₀ ..
  have hP_c1 : P.c₁ = φ.vertexCell t.1.2.1 := PairColorPlacement3.polyad_c₁ ..
  have hP_c2 : P.c₂ = φ.vertexCell t.1.2.2 := PairColorPlacement3.polyad_c₂ ..
  have hP_01 : P.color₀₁ = ψ.pairColor ⟨(t.1.1, t.1.2.1), t.2.1⟩ :=
    PairColorPlacement3.polyad_color₀₁ ..
  have hP_02 : P.color₀₂ = ψ.pairColor ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ :=
    PairColorPlacement3.polyad_color₀₂ ..
  have hP_12 : P.color₁₂ = ψ.pairColor ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ :=
    PairColorPlacement3.polyad_color₁₂ ..
  rw [Subpolyad3.mem_support]
  simp only [k4SliceSubpolyad, mem_filter, Polyad3.mem_support_iff_coordPair_mem, coe_coordPair]
  constructor
  · rintro ⟨hwP, ⟨_, hp0, hp1, ht01⟩, ⟨_, _, hp2, ht02⟩, ⟨_, _, _, ht12⟩⟩
    have hw_mem := (Polyad3.mem_support P w).mp
      ((Polyad3.mem_support_iff_coordPair_mem).mpr hwP)
    rw [hP_c0, hP_c1, hP_c2, hP_01, hP_02, hP_12] at hw_mem
    have hcell : ∀ i, k4Put t v w.1 i ∈ φ.vertexCell i := by
      intro i
      rcases k4Omitted_cover t i with rfl | rfl | rfl | rfl
      · rw [k4Put_0]; exact hw_mem.1
      · rw [k4Put_1]; exact hw_mem.2.1
      · rw [k4Put_2]; exact hw_mem.2.2.1
      · rw [k4Put_m]; exact hv
    refine ⟨hcell, fun p => ?_, fun u hu => ?_⟩
    · rcases k4Omitted_cover t p.1.1 with h1 | h1 | h1 | h1 <;>
        rcases k4Omitted_cover t p.1.2 with h2 | h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) p.2.ne
      · rw [h1, h2, k4Put_0, k4Put_1]
        have hpeq : p = ⟨(t.1.1, t.1.2.1), t.2.1⟩ := Subtype.ext (Prod.ext h1 h2)
        rw [hpeq]; exact hw_mem.2.2.2.1
      · rw [h1, h2, k4Put_0, k4Put_2]
        have hpeq : p = ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ := Subtype.ext (Prod.ext h1 h2)
        rw [hpeq]; exact hw_mem.2.2.2.2.1
      · rw [h1, h2, k4Put_0, k4Put_m]; exact (hp0 p).1 ⟨h1, h2⟩
      · exfalso; have := p.2; rw [h1, h2] at this; exact lt_asymm t.2.1 this
      · exact absurd (h1.trans h2.symm) p.2.ne
      · rw [h1, h2, k4Put_1, k4Put_2]
        have hpeq : p = ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ := Subtype.ext (Prod.ext h1 h2)
        rw [hpeq]; exact hw_mem.2.2.2.2.2
      · rw [h1, h2, k4Put_1, k4Put_m]; exact (hp1 p).1 ⟨h1, h2⟩
      · exfalso; have := p.2; rw [h1, h2] at this; exact lt_asymm (t.2.1.trans t.2.2) this
      · exfalso; have := p.2; rw [h1, h2] at this; exact lt_asymm t.2.2 this
      · exact absurd (h1.trans h2.symm) p.2.ne
      · rw [h1, h2, k4Put_2, k4Put_m]; exact (hp2 p).1 ⟨h1, h2⟩
      · rw [h1, h2, k4Put_m, k4Put_0]; exact (hp0 p).2 ⟨h1, h2⟩
      · rw [h1, h2, k4Put_m, k4Put_1]; exact (hp1 p).2 ⟨h1, h2⟩
      · rw [h1, h2, k4Put_m, k4Put_2]; exact (hp2 p).2 ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) p.2.ne
    · have hut : u ≠ t := ne_of_mem_of_not_mem hu ht
      have hmiss : (u.1.1 ≠ t.1.2.2 ∧ u.1.2.1 ≠ t.1.2.2 ∧ u.1.2.2 ≠ t.1.2.2) ∨
          (u.1.1 ≠ t.1.2.1 ∧ u.1.2.1 ≠ t.1.2.1 ∧ u.1.2.2 ≠ t.1.2.1) ∨
          (u.1.1 ≠ t.1.1 ∧ u.1.2.1 ≠ t.1.1 ∧ u.1.2.2 ≠ t.1.1) := by
        rcases u with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, hab, hbc⟩
        rcases t with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨l, hl⟩⟩, hij, hjl⟩
        have hab' : a < b := hab
        have hbc' : b < c := hbc
        have hij' : i < j := hij
        have hjl' : j < l := hjl
        by_contra hnot
        apply hut
        have heq : a = i ∧ b = j ∧ c = l := by
          by_contra hneq
          apply hnot
          simp only [ne_eq, Fin.mk.injEq]
          omega
        rcases heq with ⟨rfl, rfl, rfl⟩
        rfl
      have htop_congr : ∀ {g₁ g₂ : Fin 4 → V},
          g₁ u.1.1 = g₂ u.1.1 → g₁ u.1.2.1 = g₂ u.1.2.1 → g₁ u.1.2.2 = g₂ u.1.2.2 →
          k4TopHolds H g₁ u → k4TopHolds H g₂ u := by
        intro g₁ g₂ e1 e2 e3 h
        have heq :
            ![g₁ u.1.1, g₁ u.1.2.1, g₁ u.1.2.2] = ![g₂ u.1.1, g₂ u.1.2.1, g₂ u.1.2.2] := by
          simp [e1, e2, e3]
        dsimp only [k4TopHolds] at h ⊢
        rwa [← heq]
      have h01ne : t.1.1 ≠ t.1.2.1 := t.2.1.ne
      have h02ne : t.1.1 ≠ t.1.2.2 := (t.2.1.trans t.2.2).ne
      have h12ne : t.1.2.1 ≠ t.1.2.2 := t.2.2.ne
      rcases hmiss with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have hc : ∀ i, i ≠ t.1.2.2 → i = t.1.1 ∨ i = t.1.2.1 ∨ i = m := by
          intro i hi
          rcases k4Omitted_cover t i with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl hi
          · exact Or.inr (Or.inr rfl)
        have h_u := ht01 u hu (hc _ h1) (hc _ h2) (hc _ h3)
        have heq_i : ∀ i, i = t.1.1 ∨ i = t.1.2.1 ∨ i = m →
            update (update (fun _ => v) t.1.1 (w.1 0)) t.1.2.1 (w.1 1) i = k4Put t v w.1 i := by
          intro i hi
          rcases hi with rfl | rfl | rfl
          · rw [k4Put_0]; simp [h01ne]
          · rw [k4Put_1]; simp
          · rw [k4Put_m]; simp [m, hm0, hm1]
        exact htop_congr (heq_i _ (hc _ h1)) (heq_i _ (hc _ h2)) (heq_i _ (hc _ h3)) h_u
      · have hc : ∀ i, i ≠ t.1.2.1 → i = t.1.1 ∨ i = t.1.2.2 ∨ i = m := by
          intro i hi
          rcases k4Omitted_cover t i with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd rfl hi
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have h_u := ht02 u hu (hc _ h1) (hc _ h2) (hc _ h3)
        have heq_i : ∀ i, i = t.1.1 ∨ i = t.1.2.2 ∨ i = m →
            update (update (fun _ => v) t.1.1 (w.1 0)) t.1.2.2 (w.1 2) i = k4Put t v w.1 i := by
          intro i hi
          rcases hi with rfl | rfl | rfl
          · rw [k4Put_0]; simp [h02ne]
          · rw [k4Put_2]; simp
          · rw [k4Put_m]; simp [m, hm0, hm2]
        exact htop_congr (heq_i _ (hc _ h1)) (heq_i _ (hc _ h2)) (heq_i _ (hc _ h3)) h_u
      · have hc : ∀ i, i ≠ t.1.1 → i = t.1.2.1 ∨ i = t.1.2.2 ∨ i = m := by
          intro i hi
          rcases k4Omitted_cover t i with rfl | rfl | rfl | rfl
          · exact absurd rfl hi
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have h_u := ht12 u hu (hc _ h1) (hc _ h2) (hc _ h3)
        have heq_i : ∀ i, i = t.1.2.1 ∨ i = t.1.2.2 ∨ i = m →
            update (update (fun _ => v) t.1.2.1 (w.1 1)) t.1.2.2 (w.1 2) i = k4Put t v w.1 i := by
          intro i hi
          rcases hi with rfl | rfl | rfl
          · rw [k4Put_1]; simp [h12ne]
          · rw [k4Put_2]; simp
          · rw [k4Put_m]; simp [m, hm1, hm2]
        exact htop_congr (heq_i _ (hc _ h1)) (heq_i _ (hc _ h2)) (heq_i _ (hc _ h3)) h_u
  · rintro ⟨hcell, hpair, htop⟩
    have hwP : w ∈ P.support := by
      rw [Polyad3.mem_support, hP_c0, hP_c1, hP_c2, hP_01, hP_02, hP_12]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [k4Put_0] using hcell t.1.1
      · simpa [k4Put_1] using hcell t.1.2.1
      · simpa [k4Put_2] using hcell t.1.2.2
      · have h01 := hpair ⟨(t.1.1, t.1.2.1), t.2.1⟩
        rw [k4Put_0, k4Put_1] at h01
        exact h01
      · have h02 := hpair ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩
        rw [k4Put_0, k4Put_2] at h02
        exact h02
      · have h12 := hpair ⟨(t.1.2.1, t.1.2.2), t.2.2⟩
        rw [k4Put_1, k4Put_2] at h12
        exact h12
    have hwP' := (Polyad3.mem_support_iff_coordPair_mem).mp hwP
    have hmkP : ∀ a : Fin 4, ∀ u : V, k4Put t v w.1 a = u →
        ∀ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
          (p.1.1 = a ∧ p.1.2 = m →
            C.skeleton.pairColors.colorOfPair u v = some (ψ.pairColor p)) ∧
          (p.1.1 = m ∧ p.1.2 = a →
            C.skeleton.pairColors.colorOfPair v u = some (ψ.pairColor p)) := by
      intro a u hau p
      constructor
      · rintro ⟨hp1, hp2⟩
        have hp := hpair p
        rw [hp1, hp2, hau, k4Put_m] at hp
        exact hp
      · rintro ⟨hp1, hp2⟩
        have hp := hpair p
        rw [hp1, hp2, hau, k4Put_m] at hp
        exact hp
    have hmkT : ∀ a b : Fin 4, a ≠ b → a ≠ m → b ≠ m →
        ∀ u₁ u₂ : V, k4Put t v w.1 a = u₁ → k4Put t v w.1 b = u₂ →
        ∀ u ∈ s, (u.1.1 = a ∨ u.1.1 = b ∨ u.1.1 = m) →
          (u.1.2.1 = a ∨ u.1.2.1 = b ∨ u.1.2.1 = m) →
          (u.1.2.2 = a ∨ u.1.2.2 = b ∨ u.1.2.2 = m) →
          k4TopHolds H (update (update (fun _ => v) a u₁) b u₂) u := by
      intro a b hab ham hbm u₁ u₂ h1 h2 u hu ha1 ha2 ha3
      have heq : ∀ i, (i = a ∨ i = b ∨ i = m) →
          update (update (fun _ => v) a u₁) b u₂ i = k4Put t v w.1 i := by
        intro i hi
        rcases hi with rfl | rfl | rfl
        · simp [hab, h1]
        · simp [h2]
        · simp [ham.symm, hbm.symm, k4Put_m, m]
      have htu := htop u hu
      have hv' : ![update (update (fun _ => v) a u₁) b u₂ u.1.1,
          update (update (fun _ => v) a u₁) b u₂ u.1.2.1,
          update (update (fun _ => v) a u₁) b u₂ u.1.2.2] =
          ![k4Put t v w.1 u.1.1, k4Put t v w.1 u.1.2.1, k4Put t v w.1 u.1.2.2] := by
        simp [heq _ ha1, heq _ ha2, heq _ ha3]
      dsimp only [k4TopHolds] at htu ⊢
      rwa [hv']
    refine ⟨hwP',
      ⟨hwP'.1, hmkP _ _ (k4Put_0 t v w.1), hmkP _ _ (k4Put_1 t v w.1),
        hmkT _ _ t.2.1.ne hm0.symm hm1.symm _ _ (k4Put_0 t v w.1) (k4Put_1 t v w.1)⟩,
      ⟨hwP'.2.1, hmkP _ _ (k4Put_0 t v w.1), hmkP _ _ (k4Put_2 t v w.1),
        hmkT _ _ (t.2.1.trans t.2.2).ne hm0.symm hm2.symm _ _
          (k4Put_0 t v w.1) (k4Put_2 t v w.1)⟩,
      ⟨hwP'.2.2, hmkP _ _ (k4Put_1 t v w.1), hmkP _ _ (k4Put_2 t v w.1),
        hmkT _ _ t.2.2.ne hm1.symm hm2.symm _ _ (k4Put_1 t v w.1) (k4Put_2 t v w.1)⟩⟩

private lemma k4_polyad_card_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {C : TriadicComplex3 V} {φ : PatternPlacement3 C k4Pattern} (hφ : φ.Transversal)
    {ψ : PairColorPlacement3 φ}
    {ρ ε_lower : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hpair_lb : ∀ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
      ρ ≤ (pairColorDensity C.skeleton.pairColors (ψ.pairColor p)
        (φ.vertexCell p.1.1) (φ.vertexCell p.1.2) : ℝ))
    (hlower : C.skeleton.IsPairColorRegular ε_lower)
    (hε_lower : ε_lower ≤ ρ ^ 12 / 200) (t : K4Tri) :
    let A : Fin 4 → Finset V := φ.vertexCell
    let dp : {p : Fin 4 × Fin 4 // p.1 < p.2} → ℝ := fun p =>
      (pairColorDensity C.skeleton.pairColors (ψ.pairColor p) (A p.1.1) (A p.1.2) : ℝ)
    let d_tri : ℝ := dp ⟨(t.1.1, t.1.2.1), t.2.1⟩ *
      dp ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ *
      dp ⟨(t.1.2.1, t.1.2.2), t.2.2⟩
    let vol3 : ℝ := (#(A t.1.1) : ℝ) * (#(A t.1.2.1) : ℝ) * (#(A t.1.2.2) : ℝ)
    let P := ψ.polyad t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2
    (1 / 2) * d_tri * vol3 ≤ (#P.support : ℝ) ∧
    (#P.support : ℝ) ≤ (3 / 2) * d_tri * vol3 := by
  classical
  intro A dp d_tri vol3 P
  let idx : Fin 3 → Fin 4 := ![t.1.1, t.1.2.1, t.1.2.2]
  have hidx_inj : Injective idx := by
    intro a b hab
    obtain ⟨h01, h12⟩ := t.2
    fin_cases a <;> fin_cases b <;>
      simp_all [idx, h01.ne, h12.ne, (h01.trans h12).ne, h01.ne', h12.ne', (h01.trans h12).ne']
  have hdtri_ge : ρ ^ 3 ≤ d_tri := by
    have h1 : ρ ≤ dp ⟨(t.1.1, t.1.2.1), t.2.1⟩ := hpair_lb _
    have h2 : ρ ≤ dp ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ := hpair_lb _
    have h3 : ρ ≤ dp ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ := hpair_lb _
    have h1n : 0 ≤ dp ⟨(t.1.1, t.1.2.1), t.2.1⟩ := hρ.le.trans h1
    have h2n : 0 ≤ dp ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ := hρ.le.trans h2
    have hpow : ρ ^ 3 = ρ * ρ * ρ := by ring
    rw [hpow]
    exact mul_le_mul (mul_le_mul h1 h2 hρ.le h1n) h3 hρ.le (mul_nonneg h1n h2n)
  have hP_count : |(#P.support : ℝ) - vol3 * d_tri| ≤ 3 * ε_lower * vol3 := by
    let A3 : Fin 3 → Finset V := fun i => A (idx i)
    let c3 : {p : Fin 3 × Fin 3 // p.1 < p.2} → Fin C.pairColorCount := fun p =>
      ψ.pairColor ⟨(idx p.1.1, idx p.1.2), by
        rcases p with ⟨⟨a, b⟩, hab⟩
        fin_cases a <;> fin_cases b <;> dsimp only [idx] at hab ⊢
        · exact absurd hab (by decide)
        · exact t.2.1
        · exact t.2.1.trans t.2.2
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)
        · exact t.2.2
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)⟩
    have h3 := hlower.abs_card_filter_colorOfPair_sub_prod_le A3
      (fun i => φ.vertexCell_mem (idx i))
      (((PatternPlacement3.transversal_iff φ).mp hφ).comp hidx_inj) c3
    have hP_c0 : P.c₀ = A t.1.1 := PairColorPlacement3.polyad_c₀ ..
    have hP_c1 : P.c₁ = A t.1.2.1 := PairColorPlacement3.polyad_c₁ ..
    have hP_c2 : P.c₂ = A t.1.2.2 := PairColorPlacement3.polyad_c₂ ..
    have hP_01 : P.color₀₁ = ψ.pairColor ⟨(t.1.1, t.1.2.1), t.2.1⟩ :=
      PairColorPlacement3.polyad_color₀₁ ..
    have hP_02 : P.color₀₂ = ψ.pairColor ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ :=
      PairColorPlacement3.polyad_color₀₂ ..
    have hP_12 : P.color₁₂ = ψ.pairColor ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ :=
      PairColorPlacement3.polyad_color₁₂ ..
    have hcard_eq : #P.support = #{g ∈ Fintype.piFinset A3 |
        ∀ p : {p : Fin 3 × Fin 3 // p.1 < p.2},
          C.skeleton.pairColors.colorOfPair (g p.1.1) (g p.1.2) = some (c3 p)} := by
      refine card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        have hm := (Polyad3.mem_support P w).mp hw
        rw [hP_c0, hP_c1, hP_c2, hP_01, hP_02, hP_12] at hm
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, fun p => ?_⟩
        · fin_cases i
          · exact hm.1
          · exact hm.2.1
          · exact hm.2.2.1
        · rcases p with ⟨⟨a, b⟩, hab⟩
          fin_cases a <;> fin_cases b <;> dsimp only [c3, idx] at hab ⊢
          · exact absurd hab (by decide)
          · exact hm.2.2.2.1
          · exact hm.2.2.2.2.1
          · exact absurd hab (by decide)
          · exact absurd hab (by decide)
          · exact hm.2.2.2.2.2
          · exact absurd hab (by decide)
          · exact absurd hab (by decide)
          · exact absurd hab (by decide)
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
      · intro g hg
        obtain ⟨hcell, hcol⟩ := mem_filter.mp hg
        have hinj : Injective g := by
          intro a b hab
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · simpa [hab] using hcol ⟨(a, b), hlt⟩
          · simpa [hab] using hcol ⟨(b, a), hlt⟩
        refine ⟨⟨g, hinj⟩, (Polyad3.mem_support P ⟨g, hinj⟩).mpr ?_, rfl⟩
        rw [hP_c0, hP_c1, hP_c2, hP_01, hP_02, hP_12]
        have hc := Fintype.mem_piFinset.mp hcell
        exact ⟨hc 0, hc 1, hc 2, hcol ⟨(0, 1), by decide⟩,
          hcol ⟨(0, 2), by decide⟩, hcol ⟨(1, 2), by decide⟩⟩
    have hprodA : (∏ i : Fin 3, (#(A3 i) : ℝ)) = vol3 := by
      simp [A3, idx, vol3, Fin.prod_univ_three, mul_assoc]
    have hprodC : (∏ p : {p : Fin 3 × Fin 3 // p.1 < p.2},
        (pairColorDensity C.skeleton.pairColors (c3 p) (A3 p.1.1) (A3 p.1.2) : ℝ)) = d_tri := by
      have hfin : (univ : Finset {p : Fin 3 × Fin 3 // p.1 < p.2}) =
          {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
      rw [hfin, prod_insert (by decide), prod_insert (by decide), prod_singleton]
      simp only [d_tri, dp, c3, A3, idx, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact (mul_assoc _ _ _).symm
    have hch3 : ((Fintype.card (Fin 3)).choose 2 : ℝ) = 3 := by norm_num
    rw [← hcard_eq, hprodA, hprodC, hch3] at h3
    exact h3
  have hP_lb : (1 / 2) * d_tri * vol3 ≤ (#P.support : ℝ) := by
    rw [abs_le] at hP_count
    have hρ3_pos : 0 < ρ ^ 3 := pow_pos hρ 3
    have hρ12 : ρ ^ 12 ≤ ρ ^ 3 := by
      have h9 : ρ ^ 9 ≤ 1 := pow_le_one₀ hρ.le hρ1
      have : ρ ^ 12 = ρ ^ 3 * ρ ^ 9 := by ring
      nlinarith
    have h3ε : 3 * ε_lower ≤ (1 / 2) * d_tri := by linarith
    have hv3 : 0 ≤ vol3 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    nlinarith
  have hP_ub : (#P.support : ℝ) ≤ (3 / 2) * d_tri * vol3 := by
    rw [abs_le] at hP_count
    have hρ3_pos : 0 < ρ ^ 3 := pow_pos hρ 3
    have hρ12 : ρ ^ 12 ≤ ρ ^ 3 := by
      have h9 : ρ ^ 9 ≤ 1 := pow_le_one₀ hρ.le hρ1
      have : ρ ^ 12 = ρ ^ 3 * ρ ^ 9 := by ring
      nlinarith
    have h3ε : 3 * ε_lower ≤ (1 / 2) * d_tri := by linarith
    have hv3 : 0 ≤ vol3 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    nlinarith
  exact ⟨hP_lb, hP_ub⟩

private lemma k4_slice_overlap {V : Type*} [Fintype V] [DecidableEq V]
    {C : TriadicComplex3 V} {H : Colored3Graph Bool V}
    {φ : PatternPlacement3 C k4Pattern} (hφ : φ.Transversal)
    {ψ : PairColorPlacement3 φ}
    {ρ ε_lower : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hpair_lb : ∀ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
      ρ ≤ (pairColorDensity C.skeleton.pairColors (ψ.pairColor p)
        (φ.vertexCell p.1.1) (φ.vertexCell p.1.2) : ℝ))
    (hlower : C.skeleton.IsPairColorRegular ε_lower)
    (hε_lower : ε_lower ≤ ρ ^ 12 / 200)
    {s : Finset K4Tri} {t : K4Tri} (ht : t ∉ s) :
    let m := k4Omitted t
    let A : Fin 4 → Finset V := φ.vertexCell
    let dp : {p : Fin 4 × Fin 4 // p.1 < p.2} → ℝ := fun p =>
      (pairColorDensity C.skeleton.pairColors (ψ.pairColor p) (A p.1.1) (A p.1.2) : ℝ)
    let dpSym (a b : Fin 4) : ℝ :=
      if h : a < b then dp ⟨(a, b), h⟩ else if h' : b < a then dp ⟨(b, a), h'⟩ else 1
    let p_m : ℝ := dpSym t.1.1 m * dpSym t.1.2.1 m * dpSym t.1.2.2 m
    let d_tri : ℝ := dp ⟨(t.1.1, t.1.2.1), t.2.1⟩ *
      dp ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ *
      dp ⟨(t.1.2.1, t.1.2.2), t.2.2⟩
    let vol3 : ℝ := (#(A t.1.1) : ℝ) * (#(A t.1.2.1) : ℝ) * (#(A t.1.2.2) : ℝ)
    let P := ψ.polyad t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2
    (1 / 2) * d_tri * vol3 ≤ (#P.support : ℝ) ∧
    (#P.support : ℝ) ≤ (3 / 2) * d_tri * vol3 ∧
    (∑ v ∈ A m, ∑ w ∈ A m,
      (#((k4SliceSubpolyad H ψ s t v).support ∩ (k4SliceSubpolyad H ψ s t w).support) : ℝ)) ≤
      5 * p_m ^ 2 * (#P.support : ℝ) * (#(A m) : ℝ) ^ 2 := by
  classical
  intro m A dp dpSym p_m d_tri vol3 P
  obtain ⟨hP_lb, hP_ub⟩ := k4_polyad_card_bounds hφ hρ hρ1 hpair_lb hlower hε_lower t
  obtain ⟨hm0, hm1, hm2⟩ := k4Omitted_ne t
  have hpm_ge : ρ ^ 3 ≤ p_m := by
    have h1 : ρ ≤ dpSym t.1.1 m := by
      dsimp only [dpSym]; split_ifs with h1 h2
      · exact hpair_lb _
      · exact hpair_lb _
      · exfalso; exact hm0 (le_antisymm (not_lt.mp h1) (not_lt.mp h2))
    have h2 : ρ ≤ dpSym t.1.2.1 m := by
      dsimp only [dpSym]; split_ifs with h1 h2
      · exact hpair_lb _
      · exact hpair_lb _
      · exfalso; exact hm1 (le_antisymm (not_lt.mp h1) (not_lt.mp h2))
    have h3 : ρ ≤ dpSym t.1.2.2 m := by
      dsimp only [dpSym]; split_ifs with h1 h2
      · exact hpair_lb _
      · exact hpair_lb _
      · exfalso; exact hm2 (le_antisymm (not_lt.mp h1) (not_lt.mp h2))
    have h1n : 0 ≤ dpSym t.1.1 m := hρ.le.trans h1
    have h2n : 0 ≤ dpSym t.1.2.1 m := hρ.le.trans h2
    have hpow : ρ ^ 3 = ρ * ρ * ρ := by ring
    rw [hpow]
    exact mul_le_mul (mul_le_mul h1 h2 hρ.le h1n) h3 hρ.le (mul_nonneg h1n h2n)
  have hdtri_ge : ρ ^ 3 ≤ d_tri := by
    have h1 : ρ ≤ dp ⟨(t.1.1, t.1.2.1), t.2.1⟩ := hpair_lb _
    have h2 : ρ ≤ dp ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ := hpair_lb _
    have h3 : ρ ≤ dp ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ := hpair_lb _
    have h1n : 0 ≤ dp ⟨(t.1.1, t.1.2.1), t.2.1⟩ := hρ.le.trans h1
    have h2n : 0 ≤ dp ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ := hρ.le.trans h2
    have hpow : ρ ^ 3 = ρ * ρ * ρ := by ring
    rw [hpow]
    exact mul_le_mul (mul_le_mul h1 h2 hρ.le h1n) h3 hρ.le (mul_nonneg h1n h2n)
  refine ⟨hP_lb, hP_ub, ?_⟩
  let idx5 : Fin 5 → Fin 4 := ![t.1.1, t.1.2.1, t.1.2.2, m, m]
  let A5 : Fin 5 → Finset V := fun i => A (idx5 i)
  let E5 : Finset {p : Fin 5 × Fin 5 // p.1 < p.2} :=
    univ.filter fun p => ¬(p.1.1 = 3 ∧ p.1.2 = 4)
  let c5 : {p : Fin 5 × Fin 5 // p.1 < p.2} → Fin C.pairColorCount := fun p =>
    if hlt : idx5 p.1.1 < idx5 p.1.2 then ψ.pairColor ⟨(idx5 p.1.1, idx5 p.1.2), hlt⟩
    else if hgt : idx5 p.1.2 < idx5 p.1.1 then
      C.skeleton.pairColors.rev (ψ.pairColor ⟨(idx5 p.1.2, idx5 p.1.1), hgt⟩)
    else ψ.pairColor ⟨(t.1.1, t.1.2.1), t.2.1⟩
  have hidx5_ne : ∀ p ∈ E5, idx5 p.1.1 ≠ idx5 p.1.2 := by
    intro p hp
    simp only [E5, mem_filter, mem_univ, true_and] at hp
    rcases p with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> dsimp only [idx5] at hab hp ⊢
    all_goals
      first | exact absurd hab (by decide)
            | exact t.2.1.ne | exact (t.2.1.trans t.2.2).ne | exact t.2.2.ne
            | exact hm0.symm | exact hm1.symm | exact hm2.symm | exact (hp ⟨rfl, rfl⟩).elim
  have h5 := C.skeleton.pairColors.abs_card_filter_colorOfPair_sub_prod_le A5 c5 E5
    (fun p hp => C.skeleton.vertexPart.disjoint (φ.vertexCell_mem _) (φ.vertexCell_mem _)
      (((PatternPlacement3.transversal_iff φ).mp hφ).ne (hidx5_ne p hp)))
    (fun p _ => hlower.isRegularPair (φ.vertexCell_mem _) (φ.vertexCell_mem _))
  have hsum_le_5 : (∑ v ∈ A m, ∑ w ∈ A m,
      (#((k4SliceSubpolyad H ψ s t v).support ∩ (k4SliceSubpolyad H ψ s t w).support) : ℝ)) ≤
      (#{g ∈ Fintype.piFinset A5 | ∀ p ∈ E5,
        C.skeleton.pairColors.colorOfPair (g p.1.1) (g p.1.2) = some (c5 p)} : ℝ) := by
    have hsum_nat : (∑ v ∈ A m, ∑ w ∈ A m,
        #((k4SliceSubpolyad H ψ s t v).support ∩ (k4SliceSubpolyad H ψ s t w).support)) ≤
        #{g ∈ Fintype.piFinset A5 | ∀ p ∈ E5,
          C.skeleton.pairColors.colorOfPair (g p.1.1) (g p.1.2) = some (c5 p)} := by
      rw [← sum_product', ← card_sigma]
      refine card_le_card_of_injOn
        (fun z : (_ : V × V) × {x : Fin 3 → V // Injective x} =>
          ![z.2.1 0, z.2.1 1, z.2.1 2, z.1.1, z.1.2]) ?_ ?_
      · intro ⟨⟨v, w⟩, x⟩ hz
        obtain ⟨hvw, hx⟩ := mem_sigma.mp hz
        obtain ⟨hv, hw⟩ := mem_product.mp hvw
        obtain ⟨hxv, hxw⟩ := mem_inter.mp hx
        obtain ⟨hcv, hrv, -⟩ := (k4SliceSubpolyad_mem_support H ψ ht hv x).mp hxv
        obtain ⟨hcw, hrw, -⟩ := (k4SliceSubpolyad_mem_support H ψ ht hw x).mp hxw
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, fun p hp => ?_⟩
        · fin_cases i
          · simpa [A5, idx5, k4Put_0] using hcv t.1.1
          · simpa [A5, idx5, k4Put_1] using hcv t.1.2.1
          · simpa [A5, idx5, k4Put_2] using hcv t.1.2.2
          · exact hv
          · exact hw
        · have hcol_of : ∀ (a b : Fin 4) (u₁ u₂ : V),
              (∀ q : {q : Fin 4 × Fin 4 // q.1 < q.2},
                (q.1.1 = a ∧ q.1.2 = b →
                  C.skeleton.pairColors.colorOfPair u₁ u₂ = some (ψ.pairColor q)) ∧
                (q.1.1 = b ∧ q.1.2 = a →
                  C.skeleton.pairColors.colorOfPair u₂ u₁ = some (ψ.pairColor q))) →
              a ≠ b →
              C.skeleton.pairColors.colorOfPair u₁ u₂ =
                some (if hlt : a < b then ψ.pairColor ⟨(a, b), hlt⟩
                  else if hgt : b < a then
                    C.skeleton.pairColors.rev (ψ.pairColor ⟨(b, a), hgt⟩)
                  else ψ.pairColor ⟨(t.1.1, t.1.2.1), t.2.1⟩) := by
            intro a b u₁ u₂ hq hab
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · simp only [hlt, ↓reduceDIte]
              exact (hq ⟨(a, b), hlt⟩).1 ⟨rfl, rfl⟩
            · simp only [not_lt.mpr hgt.le, hgt, ↓reduceDIte]
              have hrev := (hq ⟨(b, a), hgt⟩).2 ⟨rfl, rfl⟩
              have hsw := PairColorSystem.colorOfPair_swap C.skeleton.pairColors u₂ u₁
              rw [hrev] at hsw
              simp only [Option.map_some] at hsw
              convert hsw
              exact congrArg ψ.pairColor (Subtype.ext rfl)
          have hcol_rv : ∀ (a b : Fin 4) (u₁ u₂ : V),
              k4Put t v x.1 a = u₁ → k4Put t v x.1 b = u₂ → a ≠ b →
              C.skeleton.pairColors.colorOfPair u₁ u₂ =
                some (if hlt : a < b then ψ.pairColor ⟨(a, b), hlt⟩
                  else if hgt : b < a then
                    C.skeleton.pairColors.rev (ψ.pairColor ⟨(b, a), hgt⟩)
                  else ψ.pairColor ⟨(t.1.1, t.1.2.1), t.2.1⟩) := by
            intro a b u₁ u₂ ha hb hab
            refine hcol_of a b u₁ u₂ (fun q => ⟨?_, ?_⟩) hab
            · rintro ⟨hq1, hq2⟩; have := hrv q; rwa [hq1, hq2, ha, hb] at this
            · rintro ⟨hq1, hq2⟩; have := hrv q; rwa [hq1, hq2, ha, hb] at this
          have hcol_rw : ∀ (a b : Fin 4) (u₁ u₂ : V),
              k4Put t w x.1 a = u₁ → k4Put t w x.1 b = u₂ → a ≠ b →
              C.skeleton.pairColors.colorOfPair u₁ u₂ =
                some (if hlt : a < b then ψ.pairColor ⟨(a, b), hlt⟩
                  else if hgt : b < a then
                    C.skeleton.pairColors.rev (ψ.pairColor ⟨(b, a), hgt⟩)
                  else ψ.pairColor ⟨(t.1.1, t.1.2.1), t.2.1⟩) := by
            intro a b u₁ u₂ ha hb hab
            refine hcol_of a b u₁ u₂ (fun q => ⟨?_, ?_⟩) hab
            · rintro ⟨hq1, hq2⟩; have := hrw q; rwa [hq1, hq2, ha, hb] at this
            · rintro ⟨hq1, hq2⟩; have := hrw q; rwa [hq1, hq2, ha, hb] at this
          rcases p with ⟨⟨a, b⟩, hab⟩
          simp only [E5, mem_filter, mem_univ, true_and] at hp
          fin_cases a <;> fin_cases b <;> dsimp only [c5, idx5] at hab hp ⊢
          all_goals
            first | exact absurd hab (by decide) | exact (hp ⟨rfl, rfl⟩).elim
                  | exact hcol_rv t.1.1 t.1.2.1 _ _ (k4Put_0 t v x.1) (k4Put_1 t v x.1) t.2.1.ne
                  | exact hcol_rv t.1.1 t.1.2.2 _ _ (k4Put_0 t v x.1) (k4Put_2 t v x.1)
                      (t.2.1.trans t.2.2).ne
                  | exact hcol_rv t.1.1 m _ _ (k4Put_0 t v x.1) (k4Put_m t v x.1) hm0.symm
                  | exact hcol_rw t.1.1 m _ _ (k4Put_0 t w x.1) (k4Put_m t w x.1) hm0.symm
                  | exact hcol_rv t.1.2.1 t.1.2.2 _ _ (k4Put_1 t v x.1) (k4Put_2 t v x.1) t.2.2.ne
                  | exact hcol_rv t.1.2.1 m _ _ (k4Put_1 t v x.1) (k4Put_m t v x.1) hm1.symm
                  | exact hcol_rw t.1.2.1 m _ _ (k4Put_1 t w x.1) (k4Put_m t w x.1) hm1.symm
                  | exact hcol_rv t.1.2.2 m _ _ (k4Put_2 t v x.1) (k4Put_m t v x.1) hm2.symm
                  | exact hcol_rw t.1.2.2 m _ _ (k4Put_2 t w x.1) (k4Put_m t w x.1) hm2.symm
      · intro ⟨⟨v₁, w₁⟩, x₁⟩ _ ⟨⟨v₂, w₂⟩, x₂⟩ _ heq
        have h0 : x₁.1 0 = x₂.1 0 := congrFun heq 0
        have h1 : x₁.1 1 = x₂.1 1 := congrFun heq 1
        have h2 : x₁.1 2 = x₂.1 2 := congrFun heq 2
        have h3 : v₁ = v₂ := congrFun heq 3
        have h4 : w₁ = w₂ := congrFun heq 4
        refine Sigma.ext (Prod.ext h3 h4) (heq_of_eq (Subtype.ext ?_))
        funext a; fin_cases a <;> assumption
    simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hsum_nat
  have hvol5 : (∏ i : Fin 5, (#(A5 i) : ℝ)) = vol3 * (#(A m) : ℝ) ^ 2 := by
    simp [A5, idx5, vol3, Fin.prod_univ_five]
    ring
  have hE5_card : (#E5 : ℝ) = 9 := by
    have : #E5 = 9 := by decide
    exact_mod_cast this
  have hprod5 : (∏ p ∈ E5, (pairColorDensity C.skeleton.pairColors (c5 p)
      (A5 p.1.1) (A5 p.1.2) : ℝ)) = d_tri * p_m ^ 2 := by
    have hdp_rev : ∀ (a b : Fin 4), a ≠ b →
        (pairColorDensity C.skeleton.pairColors
          (if hlt : a < b then ψ.pairColor ⟨(a, b), hlt⟩
           else if hgt : b < a then C.skeleton.pairColors.rev (ψ.pairColor ⟨(b, a), hgt⟩)
           else ψ.pairColor ⟨(t.1.1, t.1.2.1), t.2.1⟩) (A a) (A b) : ℝ) = dpSym a b := by
      intro a b hab
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · simp only [hlt, ↓reduceDIte, dpSym, dp]; rfl
      · simp only [not_lt.mpr hgt.le, hgt, ↓reduceDIte, dpSym, dp]
        have hsw : pairColorDensity C.skeleton.pairColors
            (C.skeleton.pairColors.rev (ψ.pairColor ⟨(b, a), hgt⟩)) (A a) (A b) =
            pairColorDensity C.skeleton.pairColors
              (ψ.pairColor ⟨(b, a), hgt⟩) (A b) (A a) := by
          rw [pairColorDensity_swap]
        exact_mod_cast hsw
    have hE5_eq : E5 = {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
        ⟨(0, 4), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩,
        ⟨(1, 4), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(2, 4), by decide⟩} := by decide
    rw [hE5_eq]
    repeat rw [prod_insert (by decide)]
    rw [prod_singleton]
    have hidx0 : idx5 0 = t.1.1 := rfl
    have hidx1 : idx5 1 = t.1.2.1 := rfl
    have hidx2 : idx5 2 = t.1.2.2 := rfl
    have hidx3 : idx5 3 = m := rfl
    have hidx4 : idx5 4 = m := rfl
    simp only [c5, A5, hidx0, hidx1, hidx2, hidx3, hidx4]
    rw [hdp_rev t.1.1 t.1.2.1 t.2.1.ne, hdp_rev t.1.1 t.1.2.2 (t.2.1.trans t.2.2).ne,
      hdp_rev t.1.1 m hm0.symm, hdp_rev t.1.2.1 t.1.2.2 t.2.2.ne,
      hdp_rev t.1.2.1 m hm1.symm, hdp_rev t.1.2.2 m hm2.symm]
    have h01 : dpSym t.1.1 t.1.2.1 = dp ⟨(t.1.1, t.1.2.1), t.2.1⟩ := by simp [dpSym, t.2.1]
    have h02 : dpSym t.1.1 t.1.2.2 = dp ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ := by
      simp [dpSym, t.2.1.trans t.2.2]
    have h12 : dpSym t.1.2.1 t.1.2.2 = dp ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ := by simp [dpSym, t.2.2]
    rw [h01, h02, h12]
    dsimp only [d_tri, p_m]; ring
  rw [hvol5, hE5_card, hprod5, abs_le] at h5
  have h9ε : 9 * ε_lower ≤ d_tri * p_m ^ 2 := by
    have hρ9_pos : 0 < ρ ^ 9 := pow_pos hρ 9
    have hρ12 : ρ ^ 12 ≤ ρ ^ 9 := by
      have : ρ ^ 12 = ρ ^ 9 * ρ ^ 3 := by ring
      have h3le : ρ ^ 3 ≤ 1 := pow_le_one₀ hρ.le hρ1
      nlinarith
    have hprod9 : ρ ^ 9 ≤ d_tri * p_m ^ 2 := by
      have hpm_nn : 0 ≤ p_m := le_trans (pow_nonneg hρ.le 3) hpm_ge
      have hpm2 : (ρ ^ 3) ^ 2 ≤ p_m ^ 2 := by
        rw [sq, sq]; exact mul_le_mul hpm_ge hpm_ge (pow_nonneg hρ.le 3) hpm_nn
      have hmul : ρ ^ 3 * (ρ ^ 3) ^ 2 ≤ d_tri * p_m ^ 2 :=
        mul_le_mul hdtri_ge hpm2 (pow_nonneg (pow_nonneg hρ.le 3) 2)
          (le_trans (pow_nonneg hρ.le 3) hdtri_ge)
      have hpow9 : ρ ^ 9 = ρ ^ 3 * (ρ ^ 3) ^ 2 := by ring
      rwa [hpow9]
    linarith
  have hv3_nn : 0 ≤ vol3 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hnn : 0 ≤ vol3 * (#(A m) : ℝ) ^ 2 := mul_nonneg hv3_nn (sq_nonneg _)
  have h2 : vol3 * (#(A m) : ℝ) ^ 2 * (d_tri * p_m ^ 2) +
        9 * ε_lower * (vol3 * (#(A m) : ℝ) ^ 2) ≤
      2 * d_tri * p_m ^ 2 * vol3 * (#(A m) : ℝ) ^ 2 := by
    have hmul : 9 * ε_lower * (vol3 * (#(A m) : ℝ) ^ 2) ≤
        d_tri * p_m ^ 2 * (vol3 * (#(A m) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right h9ε hnn
    calc
      vol3 * (#(A m) : ℝ) ^ 2 * (d_tri * p_m ^ 2) +
          9 * ε_lower * (vol3 * (#(A m) : ℝ) ^ 2)
        ≤ vol3 * (#(A m) : ℝ) ^ 2 * (d_tri * p_m ^ 2) +
          d_tri * p_m ^ 2 * (vol3 * (#(A m) : ℝ) ^ 2) := add_le_add_right hmul _
      _ = 2 * d_tri * p_m ^ 2 * vol3 * (#(A m) : ℝ) ^ 2 := by ring
  have h3 : 2 * d_tri * p_m ^ 2 * vol3 * (#(A m) : ℝ) ^ 2 ≤
      5 * p_m ^ 2 * (#P.support : ℝ) * (#(A m) : ℝ) ^ 2 := by
    have hnn' : 0 ≤ 4 * p_m ^ 2 * (#(A m) : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
    have h4 : (1 / 2) * d_tri * vol3 * (4 * p_m ^ 2 * (#(A m) : ℝ) ^ 2) ≤
        (#P.support : ℝ) * (4 * p_m ^ 2 * (#(A m) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hP_lb hnn'
    have hsp : 0 ≤ p_m ^ 2 * (#P.support : ℝ) * (#(A m) : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)
    calc
      2 * d_tri * p_m ^ 2 * vol3 * (#(A m) : ℝ) ^ 2
        = (1 / 2) * d_tri * vol3 * (4 * p_m ^ 2 * (#(A m) : ℝ) ^ 2) := by ring
      _ ≤ (#P.support : ℝ) * (4 * p_m ^ 2 * (#(A m) : ℝ) ^ 2) := h4
      _ = 4 * (p_m ^ 2 * (#P.support : ℝ) * (#(A m) : ℝ) ^ 2) := by ring
      _ ≤ 5 * (p_m ^ 2 * (#P.support : ℝ) * (#(A m) : ℝ) ^ 2) := by linarith only [hsp]
      _ = 5 * p_m ^ 2 * (#P.support : ℝ) * (#(A m) : ℝ) ^ 2 := by ring
  have h5_ub : (#{g ∈ Fintype.piFinset A5 | ∀ p ∈ E5,
        C.skeleton.pairColors.colorOfPair (g p.1.1) (g p.1.2) = some (c5 p)} : ℝ) ≤
      5 * p_m ^ 2 * (#P.support : ℝ) * (#(A m) : ℝ) ^ 2 :=
    (sub_le_iff_le_add'.mp h5.2).trans (h2.trans h3)
  exact hsum_le_5.trans h5_ub

private lemma k4_count_step {V : Type*} [Fintype V] [DecidableEq V]
    {C : TriadicComplex3 V} {H : Colored3Graph Bool V}
    {φ : PatternPlacement3 C k4Pattern} (hφ : φ.Transversal)
    {ψ : PairColorPlacement3 φ}
    {ρ η ε_lower δ_top : ℝ} {r : ℕ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hpair_lb : ∀ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
      ρ ≤ (pairColorDensity C.skeleton.pairColors (ψ.pairColor p)
        (φ.vertexCell p.1.1) (φ.vertexCell p.1.2) : ℝ))
    (hlower : C.skeleton.IsPairColorRegular ε_lower)
    (hε_lower : ε_lower ≤ ρ ^ 12 / 200)
    (hroute : ∀ (i j l : Fin 4) (hij : i < j) (hjl : j < l),
      H.IsTopRegularOverPolyad (ψ.polyad i j l hij hjl) δ_top r)
    (hδ_top : δ_top ≤ (η ^ 4 / 100) ^ 4 / 64)
    (hr : ⌈(η ^ 4 / 100) ^ 2 / (5 * ρ ^ 3)⌉₊ + 2 ≤ r)
    (hcount0_ub : k4Count H ψ ∅ ≤
      (33 / 32) *
        (∏ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
          (pairColorDensity C.skeleton.pairColors (ψ.pairColor p)
            (φ.vertexCell p.1.1) (φ.vertexCell p.1.2) : ℝ)) *
        (∏ i : Fin 4, (#(φ.vertexCell i) : ℝ)))
    (s : Finset K4Tri) (t : K4Tri) (ht : t ∉ s) :
    |k4Count H ψ (insert t s) -
        (H.relativeDensity true (ψ.polyad t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2) : ℝ) *
          k4Count H ψ s| ≤
      6 * (η ^ 4 / 100) *
        (∏ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
          (pairColorDensity C.skeleton.pairColors (ψ.pairColor p)
            (φ.vertexCell p.1.1) (φ.vertexCell p.1.2) : ℝ)) *
        (∏ i : Fin 4, (#(φ.vertexCell i) : ℝ)) := by
  classical
  let A : Fin 4 → Finset V := φ.vertexCell
  let vol : ℝ := ∏ i : Fin 4, (#(A i) : ℝ)
  let dp : {p : Fin 4 × Fin 4 // p.1 < p.2} → ℝ := fun p =>
    (pairColorDensity C.skeleton.pairColors (ψ.pairColor p) (A p.1.1) (A p.1.2) : ℝ)
  let prodD : ℝ := ∏ p : {p : Fin 4 × Fin 4 // p.1 < p.2}, dp p
  let m := k4Omitted t
  obtain ⟨hm0, hm1, hm2⟩ := k4Omitted_ne t
  let P := ψ.polyad t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2
  let Q := k4SliceSubpolyad H ψ s t
  let δ : ℝ := η ^ 4 / 100
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    have : η ^ 4 ≤ 1 := pow_le_one₀ hη.le hη1
    dsimp only [δ]; linarith
  have hcount_s_eq : k4Count H ψ s = ∑ v ∈ A m, (#(Q v).support : ℝ) := by
    dsimp only [k4Count]
    rw [← Nat.cast_sum]
    congr 1
    rw [← card_sigma]
    refine card_bij (fun g hg =>
        ⟨g m, ⟨![g t.1.1, g t.1.2.1, g t.1.2.2], by
          have hinj := injective_of_forall_colorOfPair_eq_some (φ := φ) (ψ := ψ)
            (mem_filter.mp hg).2.1
          intro a b hab
          obtain ⟨h01, h12⟩ := t.2
          fin_cases a <;> fin_cases b <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hab
          all_goals
            first | rfl
                  | exact absurd (hinj hab) h01.ne
                  | exact absurd (hinj hab) h12.ne
                  | exact absurd (hinj hab) (h01.trans h12).ne
                  | exact absurd (hinj hab).symm h01.ne
                  | exact absurd (hinj hab).symm h12.ne
                  | exact absurd (hinj hab).symm (h01.trans h12).ne⟩⟩) ?_ ?_ ?_
    · intro g hg
      obtain ⟨hcell, hroute_g⟩ := mem_filter.mp hg
      have hg_cell := Fintype.mem_piFinset.mp hcell
      refine mem_sigma.mpr ⟨hg_cell m,
        (k4SliceSubpolyad_mem_support H ψ ht (hg_cell m) _).mpr ?_⟩
      have hput_eq : k4Put t (g m) ![g t.1.1, g t.1.2.1, g t.1.2.2] = g := by
        funext i
        rcases k4Omitted_cover t i with rfl | rfl | rfl | rfl
        · simp [k4Put_0]
        · simp [k4Put_1]
        · simp [k4Put_2]
        · simp [k4Put_m, m]
      rw [hput_eq]; exact ⟨hg_cell, hroute_g⟩
    · intro g₁ _ g₂ _ heq
      have hm_eq : g₁ m = g₂ m := congrArg Sigma.fst heq
      have hw_eq : (![g₁ t.1.1, g₁ t.1.2.1, g₁ t.1.2.2] : Fin 3 → V) =
          ![g₂ t.1.1, g₂ t.1.2.1, g₂ t.1.2.2] := by
        have := Sigma.mk.inj_iff.mp heq
        have h2 : (⟨![g₁ t.1.1, g₁ t.1.2.1, g₁ t.1.2.2], _⟩ : {w : Fin 3 → V // Injective w}) =
            ⟨![g₂ t.1.1, g₂ t.1.2.1, g₂ t.1.2.2], _⟩ := eq_of_heq this.2
        exact congrArg Subtype.val h2
      funext i
      rcases k4Omitted_cover t i with rfl | rfl | rfl | rfl
      · exact congrFun hw_eq 0
      · exact congrFun hw_eq 1
      · exact congrFun hw_eq 2
      · exact hm_eq
    · intro ⟨v, w⟩ hvw
      obtain ⟨hv, hw⟩ := mem_sigma.mp hvw
      obtain ⟨hcell, hroute_g⟩ := (k4SliceSubpolyad_mem_support H ψ ht hv w).mp hw
      refine ⟨k4Put t v w.1, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hcell, hroute_g⟩, ?_⟩
      refine Sigma.ext (k4Put_m t v w.1) ?_
      apply heq_of_eq
      refine Subtype.ext ?_
      funext a; fin_cases a
      · exact k4Put_0 t v w.1
      · exact k4Put_1 t v w.1
      · exact k4Put_2 t v w.1
  have hcount_ins_eq : k4Count H ψ (insert t s) =
      ∑ v ∈ A m, ∑ w ∈ (Q v).support,
        if H.color (Set.powersetCard.ofFinEmb 3 V ⟨w.1, w.2⟩) = true then (1 : ℝ) else 0 := by
    dsimp only [k4Count]
    have hrhs : (∑ v ∈ A m, ∑ w ∈ (Q v).support,
          if H.color (Set.powersetCard.ofFinEmb 3 V ⟨w.1, w.2⟩) = true then (1 : ℝ) else 0) =
        (((A m).sigma fun v => (Q v).support.filter fun w =>
          H.color (Set.powersetCard.ofFinEmb 3 V ⟨w.1, w.2⟩) = true).card : ℝ) := by
      rw [card_sigma, Nat.cast_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, sum_const, nsmul_one]
    rw [hrhs]
    congr 1
    refine card_bij (fun g hg =>
        ⟨g m, ⟨![g t.1.1, g t.1.2.1, g t.1.2.2], by
          have hinj := injective_of_forall_colorOfPair_eq_some (φ := φ) (ψ := ψ)
            (mem_filter.mp hg).2.1
          intro a b hab
          obtain ⟨h01, h12⟩ := t.2
          fin_cases a <;> fin_cases b <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hab
          all_goals
            first | rfl
                  | exact absurd (hinj hab) h01.ne
                  | exact absurd (hinj hab) h12.ne
                  | exact absurd (hinj hab) (h01.trans h12).ne
                  | exact absurd (hinj hab).symm h01.ne
                  | exact absurd (hinj hab).symm h12.ne
                  | exact absurd (hinj hab).symm (h01.trans h12).ne⟩⟩) ?_ ?_ ?_
    · intro g hg
      obtain ⟨hcell, hpair, htop⟩ := mem_filter.mp hg
      have hg_cell := Fintype.mem_piFinset.mp hcell
      have hput_eq : k4Put t (g m) ![g t.1.1, g t.1.2.1, g t.1.2.2] = g := by
        funext i
        rcases k4Omitted_cover t i with rfl | rfl | rfl | rfl
        · simp [k4Put_0]
        · simp [k4Put_1]
        · simp [k4Put_2]
        · simp [k4Put_m, m]
      refine mem_sigma.mpr
        ⟨hg_cell m, mem_filter.mpr ⟨(k4SliceSubpolyad_mem_support H ψ ht (hg_cell m) _).mpr ?_, ?_⟩⟩
      · rw [hput_eq]; exact ⟨hg_cell, hpair, fun u hu => htop u (mem_insert_of_mem hu)⟩
      · obtain ⟨_, hcol⟩ := htop t (mem_insert_self t s)
        exact hcol
    · intro g₁ _ g₂ _ heq
      have hm_eq : g₁ m = g₂ m := congrArg Sigma.fst heq
      have hw_eq : (![g₁ t.1.1, g₁ t.1.2.1, g₁ t.1.2.2] : Fin 3 → V) =
          ![g₂ t.1.1, g₂ t.1.2.1, g₂ t.1.2.2] := by
        have := Sigma.mk.inj_iff.mp heq
        have h2 : (⟨![g₁ t.1.1, g₁ t.1.2.1, g₁ t.1.2.2], _⟩ : {w : Fin 3 → V // Injective w}) =
            ⟨![g₂ t.1.1, g₂ t.1.2.1, g₂ t.1.2.2], _⟩ := eq_of_heq this.2
        exact congrArg Subtype.val h2
      funext i
      rcases k4Omitted_cover t i with rfl | rfl | rfl | rfl
      · exact congrFun hw_eq 0
      · exact congrFun hw_eq 1
      · exact congrFun hw_eq 2
      · exact hm_eq
    · intro ⟨v, w⟩ hvw
      obtain ⟨hv, hw_f⟩ := mem_sigma.mp hvw
      obtain ⟨hw, hcol⟩ := mem_filter.mp hw_f
      obtain ⟨hcell, hpair, htop⟩ := (k4SliceSubpolyad_mem_support H ψ ht hv w).mp hw
      refine ⟨k4Put t v w.1, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hcell, hpair, ?_⟩, ?_⟩
      · intro u hu
        rcases mem_insert.mp hu with hut | hus
        · rw [hut]
          have heq : ![k4Put t v w.1 t.1.1, k4Put t v w.1 t.1.2.1,
              k4Put t v w.1 t.1.2.2] = w.1 := by
            funext a; fin_cases a
            · exact k4Put_0 t v w.1
            · exact k4Put_1 t v w.1
            · exact k4Put_2 t v w.1
          exact ⟨by rw [heq]; exact w.2, by simpa [heq] using hcol⟩
        · exact htop u hus
      · refine Sigma.ext (k4Put_m t v w.1) ?_
        apply heq_of_eq
        refine Subtype.ext ?_
        funext a; fin_cases a
        · exact k4Put_0 t v w.1
        · exact k4Put_1 t v w.1
        · exact k4Put_2 t v w.1
  let dpSym (a b : Fin 4) : ℝ :=
    if h : a < b then dp ⟨(a, b), h⟩
    else if h' : b < a then dp ⟨(b, a), h'⟩ else 1
  let p_m : ℝ := dpSym t.1.1 m * dpSym t.1.2.1 m * dpSym t.1.2.2 m
  let d_tri : ℝ := dp ⟨(t.1.1, t.1.2.1), t.2.1⟩ *
    dp ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ *
    dp ⟨(t.1.2.1, t.1.2.2), t.2.2⟩
  let vol3 : ℝ := (#(A t.1.1) : ℝ) * (#(A t.1.2.1) : ℝ) * (#(A t.1.2.2) : ℝ)
  have hprod_split : d_tri * p_m = prodD := by
    have huniv6 : (univ : Finset {p : Fin 4 × Fin 4 // p.1 < p.2}) =
        {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
         ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by decide
    have hprod_expand : prodD =
        dp ⟨(0, 1), by decide⟩ * dp ⟨(0, 2), by decide⟩ * dp ⟨(0, 3), by decide⟩ *
        dp ⟨(1, 2), by decide⟩ * dp ⟨(1, 3), by decide⟩ * dp ⟨(2, 3), by decide⟩ := by
      dsimp only [prodD]
      rw [huniv6]
      repeat rw [prod_insert (by decide)]
      rw [prod_singleton]
      ring
    rw [hprod_expand]
    have hval := k4Omitted_cases t
    dsimp only [d_tri, p_m, dpSym, m]
    rcases hval with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    all_goals
      simp only [h0, h1, h2, h3,
        show (0 : Fin 4) < 1 by decide, show (0 : Fin 4) < 2 by decide,
        show (0 : Fin 4) < 3 by decide, show (1 : Fin 4) < 2 by decide,
        show (1 : Fin 4) < 3 by decide, show (2 : Fin 4) < 3 by decide,
        show ¬((1 : Fin 4) < 0) by decide, show ¬((2 : Fin 4) < 0) by decide,
        show ¬((3 : Fin 4) < 0) by decide, show ¬((2 : Fin 4) < 1) by decide,
        show ¬((3 : Fin 4) < 1) by decide, show ¬((3 : Fin 4) < 2) by decide,
        ↓reduceDIte]
      ring
  have hvol_split : vol3 * (#(A m) : ℝ) = vol := by
    have hval := k4Omitted_cases t
    dsimp only [vol3, vol, m]
    rw [Fin.prod_univ_four]
    rcases hval with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
      simp only [h0, h1, h2, h3] <;> ring
  have hpm_ge : ρ ^ 3 ≤ p_m := by
    have h1 : ρ ≤ dpSym t.1.1 m := by
      dsimp only [dpSym]; split_ifs with h1 h2
      · exact hpair_lb _
      · exact hpair_lb _
      · exfalso; exact hm0 (le_antisymm (not_lt.mp h1) (not_lt.mp h2))
    have h2 : ρ ≤ dpSym t.1.2.1 m := by
      dsimp only [dpSym]; split_ifs with h1 h2
      · exact hpair_lb _
      · exact hpair_lb _
      · exfalso; exact hm1 (le_antisymm (not_lt.mp h1) (not_lt.mp h2))
    have h3 : ρ ≤ dpSym t.1.2.2 m := by
      dsimp only [dpSym]; split_ifs with h1 h2
      · exact hpair_lb _
      · exact hpair_lb _
      · exfalso; exact hm2 (le_antisymm (not_lt.mp h1) (not_lt.mp h2))
    have h1n : 0 ≤ dpSym t.1.1 m := hρ.le.trans h1
    have h2n : 0 ≤ dpSym t.1.2.1 m := hρ.le.trans h2
    have hpow : ρ ^ 3 = ρ * ρ * ρ := by ring
    rw [hpow]
    exact mul_le_mul (mul_le_mul h1 h2 hρ.le h1n) h3 hρ.le (mul_nonneg h1n h2n)
  obtain ⟨_, hP_ub, hov⟩ := k4_slice_overlap (H := H) hφ hρ hρ1 hpair_lb hlower hε_lower ht
  have hdisc := abs_sum_subpolyad_discrepancy_le
    (hroute t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2)
    true hδ hδ1 (lt_of_lt_of_le (pow_pos hρ 3) hpm_ge) hδ_top (A m) Q hov
    (le_trans (Nat.add_le_add_right (Nat.ceil_mono (by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hpm_ge (by norm_num)))) 2) hr)
  have hdiff_eq : k4Count H ψ (insert t s) - (H.relativeDensity true P : ℝ) * k4Count H ψ s =
      ∑ v ∈ A m, ∑ w ∈ (Q v).support,
        ((if H.color (Set.powersetCard.ofFinEmb 3 V ⟨w.1, w.2⟩) = true then (1 : ℝ) else 0) -
          (H.relativeDensity true P : ℝ)) := by
    rw [hcount_ins_eq, hcount_s_eq, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm]
  rw [hdiff_eq]
  have hsumQ_le : ∑ v ∈ A m, (#(Q v).support : ℝ) ≤ (33 / 32) * prodD * vol := by
    rw [← hcount_s_eq]
    have hsub : k4Count H ψ s ≤ k4Count H ψ ∅ := by
      dsimp only [k4Count]
      refine Nat.cast_le.mpr (card_le_card fun g hg => ?_)
      obtain ⟨hg1, hg2, _⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨hg1, hg2, fun _ h => by cases h⟩
    exact hsub.trans hcount0_ub
  have hPterm : 2 * δ * p_m * (#P.support : ℝ) * (#(A m) : ℝ) ≤ 3 * δ * prodD * vol := by
    have h1 : 2 * δ * p_m * (#P.support : ℝ) * (#(A m) : ℝ) ≤
        2 * δ * p_m * ((3 / 2) * d_tri * vol3) * (#(A m) : ℝ) := by
      have hnn : 0 ≤ 2 * δ * p_m * (#(A m) : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ.le)
          (le_trans (pow_nonneg hρ.le 3) hpm_ge)) (Nat.cast_nonneg _)
      calc 2 * δ * p_m * (#P.support : ℝ) * (#(A m) : ℝ)
          = (2 * δ * p_m * (#(A m) : ℝ)) * (#P.support : ℝ) := by ring
        _ ≤ (2 * δ * p_m * (#(A m) : ℝ)) * ((3 / 2) * d_tri * vol3) :=
            mul_le_mul_of_nonneg_left hP_ub hnn
        _ = _ := by ring
    have h2 : 2 * δ * p_m * ((3 / 2) * d_tri * vol3) * (#(A m) : ℝ) =
        3 * δ * (d_tri * p_m) * (vol3 * (#(A m) : ℝ)) := by ring
    rw [h2, hprod_split, hvol_split] at h1
    exact h1
  have hprodD_nn : 0 ≤ prodD := prod_nonneg fun p _ => by
    dsimp only [dp]
    exact_mod_cast pairColorDensity_nonneg C.skeleton.pairColors (ψ.pairColor p) (A p.1.1) (A p.1.2)
  have hvol_nn : 0 ≤ vol := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hvolD_nn : 0 ≤ prodD * vol := mul_nonneg hprodD_nn hvol_nn
  change |∑ v ∈ A m, ∑ w ∈ (Q v).support,
      ((if H.color (Set.powersetCard.ofFinEmb 3 V ⟨w.1, w.2⟩) = true then (1 : ℝ) else 0) -
        (H.relativeDensity true P : ℝ))| ≤ 6 * δ * prodD * vol
  have hδsum : δ * (∑ v ∈ A m, (#(Q v).support : ℝ)) ≤ (33 / 32) * δ * prodD * vol := by
    calc δ * (∑ v ∈ A m, (#(Q v).support : ℝ))
        ≤ δ * ((33 / 32) * prodD * vol) := mul_le_mul_of_nonneg_left hsumQ_le hδ.le
      _ = (33 / 32) * δ * prodD * vol := by ring
  have hdisc' : |∑ v ∈ A m, ∑ w ∈ (Q v).support,
        ((if H.color (Set.powersetCard.ofFinEmb 3 V ⟨w.1, w.2⟩) = true then (1 : ℝ) else 0) -
          (H.relativeDensity true P : ℝ))| ≤
      2 * δ * p_m * (#P.support : ℝ) * (#(A m) : ℝ) + δ * ∑ v ∈ A m, (#(Q v).support : ℝ) := hdisc
  have h33 : (33 / 32) * δ * prodD * vol ≤ 3 * δ * prodD * vol := by
    have hnn : 0 ≤ δ * (prodD * vol) := mul_nonneg hδ.le hvolD_nn
    linarith
  linarith

/-- **Local `K₄⁽³⁾` counting lower bound**: along any transversal, dense, lower-regular, and
rank-`r` top-regular route `(φ, ψ)` in a triadic complex `C`, the number of induced `K₄⁽³⁾` copies
in `H` placed on `(φ, ψ)` is at least `(1 / 2) * η^4 * ρ^6 * ∏ i, |φ(i)|`. -/
theorem k4_placedInducedCopyCount_lower {V : Type*} [Fintype V] [DecidableEq V]
    {C : TriadicComplex3 V} {H : Colored3Graph Bool V}
    {φ : PatternPlacement3 C k4Pattern} (hφ : φ.Transversal)
    {ψ : PairColorPlacement3 φ}
    {ρ η ε_lower δ_top : ℝ} {r : ℕ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hpair_lb : ∀ p : {p : Fin 4 × Fin 4 // p.1 < p.2},
      ρ ≤ (pairColorDensity C.skeleton.pairColors (ψ.pairColor p)
        (φ.vertexCell p.1.1) (φ.vertexCell p.1.2) : ℝ))
    (htop_lb : ∀ (i j l : Fin 4) (hij : i < j) (hjl : j < l),
      η ≤ (H.relativeDensity true (ψ.polyad i j l hij hjl) : ℝ))
    (hlower : C.skeleton.IsPairColorRegular ε_lower)
    (hε_lower : ε_lower ≤ ρ ^ 12 / 200)
    (hroute : ∀ (i j l : Fin 4) (hij : i < j) (hjl : j < l),
      H.IsTopRegularOverPolyad (ψ.polyad i j l hij hjl) δ_top r)
    (hδ_top : δ_top ≤ (η ^ 4 / 100) ^ 4 / 64)
    (hr : ⌈(η ^ 4 / 100) ^ 2 / (5 * ρ ^ 3)⌉₊ + 2 ≤ r) :
    (1 / 2 : ℝ) * η ^ 4 * ρ ^ 6 * (∏ i : Fin 4, (#(φ.vertexCell i) : ℝ)) ≤
      (H.placedInducedCopyCount φ ψ : ℝ) := by
  classical
  let A : Fin 4 → Finset V := φ.vertexCell
  let vol : ℝ := ∏ i : Fin 4, (#(A i) : ℝ)
  let dp : {p : Fin 4 × Fin 4 // p.1 < p.2} → ℝ := fun p =>
    (pairColorDensity C.skeleton.pairColors (ψ.pairColor p) (A p.1.1) (A p.1.2) : ℝ)
  let prodD : ℝ := ∏ p : {p : Fin 4 × Fin 4 // p.1 < p.2}, dp p
  have hprodD_ge : ρ ^ 6 ≤ prodD := by
    have hcard : #(univ : Finset {p : Fin 4 × Fin 4 // p.1 < p.2}) = 6 := by decide
    calc ρ ^ 6 = ∏ _p : {p : Fin 4 × Fin 4 // p.1 < p.2}, ρ := by rw [prod_const, hcard]
      _ ≤ prodD := by dsimp only [prodD]; gcongr with p; exact hpair_lb p
  have hvol_nn : 0 ≤ vol := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hlow := abs_lowerRouteCountAt_sub_expectedLowerRouteCountAt_le (C := C) (F := k4Pattern)
    hφ ψ hlower
  have hexp_low : expectedLowerRouteCountAt φ ψ = vol * prodD :=
    expectedLowerRouteCountAt_def φ ψ
  rw [hexp_low] at hlow
  change |(lowerRouteCountAt φ ψ : ℝ) - vol * prodD| ≤
    (k4Pattern.k.choose 2 : ℝ) * ε_lower * vol at hlow
  have hch42 : (k4Pattern.k.choose 2 : ℝ) = 6 := by
    change ((Nat.choose 4 2 : ℕ) : ℝ) = 6
    rw [show Nat.choose 4 2 = 6 by decide]
    norm_num
  have h6ε : (k4Pattern.k.choose 2 : ℝ) * ε_lower ≤ (1 / 32) * prodD := by
    rw [hch42]
    have hρ6_pos : 0 < ρ ^ 6 := pow_pos hρ 6
    have hρ12 : ρ ^ 12 ≤ ρ ^ 6 := by
      have : ρ ^ 12 = ρ ^ 6 * ρ ^ 6 := by ring
      have h6le : ρ ^ 6 ≤ 1 := pow_le_one₀ hρ.le hρ1
      nlinarith
    linarith
  have hlow_ub : (lowerRouteCountAt φ ψ : ℝ) ≤ (33 / 32) * prodD * vol := by
    rw [abs_le] at hlow
    have : (k4Pattern.k.choose 2 : ℝ) * ε_lower * vol ≤ (1 / 32) * prodD * vol :=
      mul_le_mul_of_nonneg_right h6ε hvol_nn
    nlinarith
  have hlow_lb : (31 / 32) * prodD * vol ≤ (lowerRouteCountAt φ ψ : ℝ) := by
    rw [abs_le] at hlow
    have : (k4Pattern.k.choose 2 : ℝ) * ε_lower * vol ≤ (1 / 32) * prodD * vol :=
      mul_le_mul_of_nonneg_right h6ε hvol_nn
    nlinarith
  have hcount_empty : k4Count H ψ ∅ = (lowerRouteCountAt φ ψ : ℝ) := by
    dsimp only [k4Count]
    rw [lowerRouteCountAt_def, lowerRouteMaps_eq_filter_piFinset]
    congr 1
    refine card_bij (fun g _ => g) (fun g hg => ?_) (fun _ _ _ _ h => h) (fun g hg => ⟨g, ?_, rfl⟩)
    · obtain ⟨h1, h2, _⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨h1, h2, fun _ h => by cases h⟩
  have hk4_tc : ∀ (i j l : Fin k4Pattern.k) (hij : i < j) (hjl : j < l),
      k4Pattern.tripleColor i j l hij hjl = true := fun i j l hij hjl => by
    rw [FiniteColored3Pattern.tripleColor_def]
    exact Colored3Graph.color_const true _
  have hcount_univ : k4Count H ψ univ = (H.placedInducedCopyCount φ ψ : ℝ) := by
    dsimp only [k4Count]
    rw [Colored3Graph.placedInducedCopyCount_def]
    congr 1
    refine card_bij
      (fun g hg => ⟨g, injective_of_forall_colorOfPair_eq_some (φ := φ) (ψ := ψ)
        (mem_filter.mp hg).2.1⟩)
      ?_ ?_ ?_
    · intro g hg
      obtain ⟨hcell, hpair, htop⟩ := mem_filter.mp hg
      rw [Colored3Graph.mem_placedInducedCopies]
      refine ⟨?_, Fintype.mem_piFinset.mp hcell, hpair⟩
      rw [Colored3Graph.isInducedCopy_iff_forall_lt]
      intro i j l hij hjl
      obtain ⟨hinj, hcol⟩ := htop ⟨(i, j, l), hij, hjl⟩ (mem_univ _)
      have hset : Set.powersetCard.ofCard (s := {g i, g j, g l}) (by
            have := injective_of_forall_colorOfPair_eq_some (φ := φ) (ψ := ψ) hpair
            have h1 : g i ≠ g j := this.ne hij.ne
            have h2 : g i ≠ g l := this.ne (hij.trans hjl).ne
            have h3 : g j ≠ g l := this.ne hjl.ne
            simp [h1, h2, h3]) =
          Set.powersetCard.ofFinEmb 3 V ⟨![g i, g j, g l], hinj⟩ := by
        refine Subtype.ext (Finset.ext fun a => ?_)
        simp [Set.powersetCard.val_ofFinEmb, Fin.exists_fin_succ, eq_comm]
      rw [hset, hk4_tc i j l hij hjl]
      exact hcol
    · intro g₁ _ g₂ _ h
      exact congrArg DFunLike.coe h
    · intro f hf
      rw [Colored3Graph.mem_placedInducedCopies] at hf
      obtain ⟨hcopy, hcell, hpair⟩ := hf
      refine ⟨(f : Fin 4 → V), mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hcell, hpair, ?_⟩, rfl⟩
      intro t _
      have hinj : Injective ![f t.1.1, f t.1.2.1, f t.1.2.2] := by
        intro a b hab
        obtain ⟨hij, hjl⟩ := t.2
        have hne01 : f t.1.1 ≠ f t.1.2.1 := f.injective.ne hij.ne
        have hne02 : f t.1.1 ≠ f t.1.2.2 := f.injective.ne (hij.trans hjl).ne
        have hne12 : f t.1.2.1 ≠ f t.1.2.2 := f.injective.ne hjl.ne
        fin_cases a <;> fin_cases b <;>
          simp_all [hne01.symm, hne02.symm, hne12.symm]
      refine ⟨hinj, ?_⟩
      have hcol := (Colored3Graph.isInducedCopy_iff_forall_lt H k4Pattern f).mp hcopy
        t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2
      rw [hk4_tc t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2] at hcol
      have hset : Set.powersetCard.ofFinEmb 3 V ⟨![f t.1.1, f t.1.2.1, f t.1.2.2], hinj⟩ =
          Set.powersetCard.ofCard (s := {f t.1.1, f t.1.2.1, f t.1.2.2}) (by
            obtain ⟨hij, hjl⟩ := t.2
            have h1 : f t.1.1 ≠ f t.1.2.1 := f.injective.ne hij.ne
            have h2 : f t.1.1 ≠ f t.1.2.2 := f.injective.ne (hij.trans hjl).ne
            have h3 : f t.1.2.1 ≠ f t.1.2.2 := f.injective.ne hjl.ne
            simp [h1, h2, h3]) := by
        refine Subtype.ext (Finset.ext fun a => ?_)
        simp [Set.powersetCard.val_ofFinEmb, Fin.exists_fin_succ, eq_comm]
      rw [hset]
      exact hcol
  let δ : ℝ := η ^ 4 / 100
  have hcount0_ub : k4Count H ψ ∅ ≤ (33 / 32) * prodD * vol := by
    rw [hcount_empty]; exact hlow_ub
  have htele : ∀ s : Finset K4Tri,
      |k4Count H ψ s -
          (∏ t ∈ s, (H.relativeDensity true
            (ψ.polyad t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2) : ℝ)) * k4Count H ψ ∅| ≤
        (#s : ℝ) * (6 * δ * prodD * vol) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert t s ht ih =>
      rw [prod_insert ht, card_insert_of_notMem ht, Nat.cast_add, Nat.cast_one]
      let d : ℝ := (H.relativeDensity true (ψ.polyad t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2) : ℝ)
      have hd0 : 0 ≤ d := by dsimp only [d]; exact_mod_cast H.relativeDensity_nonneg _ _
      have hd1 : d ≤ 1 := by dsimp only [d]; exact_mod_cast H.relativeDensity_le_one _ _
      have hs := k4_count_step hφ hρ hρ1 hη hη1 hpair_lb hlower hε_lower hroute hδ_top hr
        hcount0_ub s t ht
      have htri : |k4Count H ψ (insert t s) - d * ((∏ u ∈ s, (H.relativeDensity true
            (ψ.polyad u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2) : ℝ)) * k4Count H ψ ∅)| ≤
          |k4Count H ψ (insert t s) - d * k4Count H ψ s| +
          d * |k4Count H ψ s - (∏ u ∈ s, (H.relativeDensity true
            (ψ.polyad u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2) : ℝ)) * k4Count H ψ ∅| := by
        have hrewrite : k4Count H ψ (insert t s) - d * ((∏ u ∈ s, (H.relativeDensity true
              (ψ.polyad u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2) : ℝ)) * k4Count H ψ ∅) =
            (k4Count H ψ (insert t s) - d * k4Count H ψ s) +
            d * (k4Count H ψ s - (∏ u ∈ s, (H.relativeDensity true
              (ψ.polyad u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2) : ℝ)) * k4Count H ψ ∅) := by ring
        rw [hrewrite]
        calc _ ≤ |k4Count H ψ (insert t s) - d * k4Count H ψ s| + |d * _| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_of_nonneg hd0]
      have hmul_ih : d * |k4Count H ψ s - (∏ u ∈ s, (H.relativeDensity true
            (ψ.polyad u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2) : ℝ)) * k4Count H ψ ∅| ≤
          (#s : ℝ) * (6 * δ * prodD * vol) := by
        calc d * |_| ≤ 1 * ((#s : ℝ) * (6 * δ * prodD * vol)) :=
              mul_le_mul hd1 ih (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      calc |k4Count H ψ (insert t s) - d * (∏ u ∈ s, (H.relativeDensity true
              (ψ.polyad u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2) : ℝ)) * k4Count H ψ ∅|
          = |k4Count H ψ (insert t s) - d * ((∏ u ∈ s, (H.relativeDensity true
              (ψ.polyad u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2) : ℝ)) * k4Count H ψ ∅)| := by
            rw [mul_assoc]
        _ ≤ _ := htri
        _ ≤ 6 * δ * prodD * vol + (#s : ℝ) * (6 * δ * prodD * vol) := add_le_add hs hmul_ih
        _ = ((#s : ℝ) + 1) * (6 * δ * prodD * vol) := by ring
  have htot := htele univ
  have hTri_card : (#(univ : Finset K4Tri) : ℝ) = 4 := by
    have : #(univ : Finset K4Tri) = 4 := by decide
    exact_mod_cast this
  rw [hcount_univ, hcount_empty, hTri_card, abs_le] at htot
  have hprod_top : η ^ 4 ≤ ∏ t : K4Tri,
      (H.relativeDensity true (ψ.polyad t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2) : ℝ) := by
    calc η ^ 4 = ∏ _t : K4Tri, η := by
          rw [prod_const, show #(univ : Finset K4Tri) = 4 by decide]
      _ ≤ _ := by gcongr with t; exact htop_lb t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2
  have hprodD_nn : 0 ≤ prodD := le_trans (pow_nonneg hρ.le 6) hprodD_ge
  have hmain : (31 / 32) * η ^ 4 * prodD * vol ≤
      (∏ t : K4Tri, (H.relativeDensity true
        (ψ.polyad t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2) : ℝ)) *
        (lowerRouteCountAt φ ψ : ℝ) := by
    have hnn1 : 0 ≤ (31 / 32) * prodD * vol :=
      mul_nonneg (mul_nonneg (by norm_num) hprodD_nn) hvol_nn
    calc (31 / 32) * η ^ 4 * prodD * vol
        = η ^ 4 * ((31 / 32) * prodD * vol) := by ring
      _ ≤ (∏ t : K4Tri, (H.relativeDensity true
            (ψ.polyad t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2) : ℝ)) *
            (lowerRouteCountAt φ ψ : ℝ) :=
          mul_le_mul hprod_top hlow_lb hnn1 (prod_nonneg fun _ _ => by
            exact_mod_cast H.relativeDensity_nonneg _ _)
  have h24δ : 4 * (6 * δ * prodD * vol) = (24 / 100) * η ^ 4 * prodD * vol := by
    dsimp only [δ]; ring
  have hstep_final : (1 / 2) * η ^ 4 * prodD * vol ≤ (H.placedInducedCopyCount φ ψ : ℝ) := by
    have : 0 ≤ η ^ 4 * prodD * vol :=
      mul_nonneg (mul_nonneg (pow_nonneg hη.le 4) hprodD_nn) hvol_nn
    linarith
  have hmon : (1 / 2 : ℝ) * η ^ 4 * ρ ^ 6 * vol ≤ (1 / 2) * η ^ 4 * prodD * vol := by
    have hnn : 0 ≤ (1 / 2) * η ^ 4 * vol :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hη.le 4)) hvol_nn
    calc (1 / 2) * η ^ 4 * ρ ^ 6 * vol = ((1 / 2) * η ^ 4 * vol) * ρ ^ 6 := by ring
      _ ≤ ((1 / 2) * η ^ 4 * vol) * prodD := mul_le_mul_of_nonneg_left hprodD_ge hnn
      _ = _ := by ring
  exact hmon.trans hstep_final

end Papers.arxiv_2503_17114
