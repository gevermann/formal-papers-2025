module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Vesna Iršič Chenoweth, Andrej
   Taranenko, "The radius capture number", arXiv:2502.10136, https://arxiv.org/abs/2502.10136.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10136.Defs
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedJohnson
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Combinatorics.SimpleGraph.Cayley
import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases

/-!
# Radius Capture Number of Vertex-Transitive Graphs

Formalizes Section 4 (*Vertex-transitive graphs*, `main.tex`,
lines 166–355) of Tanja Dravec, Vesna Iršič Chenoweth, and Andrej Taranenko, *The radius capture
number* (`arXiv:2502.10136`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_10136.IsGenerouslyTransitive`: generously transitive simple graphs
  (for any `u, v : V`, an automorphism swaps `u` and `v`).
* `Papers.arxiv_2502_10136.IsGenerouslyTransitive.radiusCaptureNumber_eq`:
  Theorem proving $\mathrm{rc}(G) = \mathrm{rad}(G) - 1$.
* `Papers.arxiv_2502_10136.isGenerouslyTransitive_mulCayley`,
  `Papers.arxiv_2502_10136.isGenerouslyTransitive_addCayley`,
  `Papers.arxiv_2502_10136.radiusCaptureNumber_mulCayley`,
  `Papers.arxiv_2502_10136.radiusCaptureNumber_addCayley`:
  Corollary for Cayley graphs of abelian groups.
* `Papers.arxiv_2502_10136.IsDistanceTransitive.isGenerouslyTransitive` and
  `Papers.arxiv_2502_10136.IsDistanceTransitive.radiusCaptureNumber_eq`:
  Lemma and Corollary.
* `Papers.arxiv_2502_10136.radius_johnsonGraph`,
  `Papers.arxiv_2502_10136.radiusCaptureNumber_johnsonGraph`:
  Corollary for Johnson graphs $J(n, k)$.
* `Papers.arxiv_2502_10136.isGenerouslyTransitive_generalizedJohnsonGraph`,
  `Papers.arxiv_2502_10136.radiusCaptureNumber_generalizedJohnsonGraph`,
  `Papers.arxiv_2502_10136.radiusCaptureNumber_kneserGraph`:
  Theorem for generalized Johnson graphs $J(n, k, i)$ and
  Kneser graphs $K(n, k)$.
* `Papers.arxiv_2502_10136.le_radiusCaptureNumber_of_exists_adj_edist_succ` and
  `Papers.arxiv_2502_10136.le_radiusCaptureNumber_of_exists_adj_dist_succ`:
  Lemma.
* `Papers.arxiv_2502_10136.cubicVT24_6` and its verified properties
  (`cubicVT24_6_isRegularOfDegree`, `cubicVT24_6_connected`, `cubicVT24_6_isVertexTransitive`,
  `cubicVT24_6_exists_subgroup_mulCayley_iso`, `cubicVT24_6_existsUnique_antipode`,
  `cubicVT24_6_radius`, `cubicVT24_6_radiusCaptureNumber`):
  the vertex-transitive Cayley graph `CubicVT[24,6]` with
  $\mathrm{rad}(G) = 5$ and $\mathrm{rc}(G) = 3 = \mathrm{rad}(G) - 2$.

## Source correspondence

* `main.tex:169`: `IsGenerouslyTransitive`.
* Theorem (`\label{thm:strongAut}`, `main.tex:171–176`):
  `IsGenerouslyTransitive.radiusCaptureNumber_eq`.
* Corollary (`\label{cor:cayley}`, `main.tex:178–184`):
  `isGenerouslyTransitive_mulCayley`, `radiusCaptureNumber_mulCayley`, and additive counterparts.
* Lemma (`\label{l:Distance-transitive}`, `main.tex:189–195`) & Corollary
  (`\label{thm:distance-transitive}`, `main.tex:200–202`):
  `IsDistanceTransitive.isGenerouslyTransitive`, `IsDistanceTransitive.radiusCaptureNumber_eq`.
* Corollary (`\label{thm:Johnson}`, `main.tex:204–210`):
  `radius_johnsonGraph`, `radiusCaptureNumber_johnsonGraph`, `radiusCaptureNumber_johnsonGraph_fin`.
* Theorem (`\label{thm:GeneralizedJohnson}`, `main.tex:221–245`):
  `isGenerouslyTransitive_generalizedJohnsonGraph`,
  `radiusCaptureNumber_generalizedJohnsonGraph`, `radiusCaptureNumber_kneserGraph`.
* Lemma (`\label{l:distance}`, `main.tex:267–273`):
  `le_radiusCaptureNumber_of_exists_adj_edist_succ`,
  `le_radiusCaptureNumber_of_exists_adj_dist_succ`.
* Figure (`\label{fig:graph-cd-rad-2}`, `main.tex:276–355`):
  `cubicVT24_6` and `cubicVT24_6_radiusCaptureNumber_eq_radius_sub_two`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2502_10136

/-! ### 1. Generously Transitive Graphs and Theorem `thm:strongAut` -/

section GenerouslyTransitive

variable {V W : Type*}

/-- A simple graph `G` on `V` is *generously transitive* if for every pair of vertices `u, v : V`
there exists a graph automorphism `φ : G ≃g G` interchanging `u` and `v` (`φ u = v` and
`φ v = u`). -/
@[expose]
def IsGenerouslyTransitive (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v ∧ φ v = u

/-- Definitional expansion of `IsGenerouslyTransitive`. -/
theorem isGenerouslyTransitive_def (G : SimpleGraph V) :
    IsGenerouslyTransitive G = ∀ u v : V, ∃ φ : G ≃g G, φ u = v ∧ φ v = u := rfl

/-- Logical characterization of `IsGenerouslyTransitive`. -/
@[simp, grind =]
theorem isGenerouslyTransitive_iff {G : SimpleGraph V} :
    IsGenerouslyTransitive G ↔ ∀ u v : V, ∃ φ : G ≃g G, φ u = v ∧ φ v = u := Iff.rfl

/-- Graph isomorphisms preserve and reflect `IsGenerouslyTransitive`. -/
theorem Iso.isGenerouslyTransitive_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    IsGenerouslyTransitive G ↔ IsGenerouslyTransitive H := by
  refine ⟨fun hG u v ↦ ?_, fun hH u v ↦ ?_⟩
  · obtain ⟨ψ, hψ1, hψ2⟩ := hG (φ.symm u) (φ.symm v)
    refine ⟨(φ.symm.trans ψ).trans φ, ?_, ?_⟩
    · simp [hψ1]
    · simp [hψ2]
  · obtain ⟨ψ, hψ1, hψ2⟩ := hH (φ u) (φ v)
    refine ⟨(φ.trans ψ).trans φ.symm, ?_, ?_⟩
    · simp [hψ1]
    · simp [hψ2]

/-- Every generously transitive graph is vertex-transitive. -/
theorem IsGenerouslyTransitive.isVertexTransitive {G : SimpleGraph V}
    (hG : IsGenerouslyTransitive G) : G.IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff]
  intro u v
  obtain ⟨φ, hφ, _⟩ := hG u v
  exact ⟨φ, hφ⟩

private lemma iso_eccent_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (u : V) :
    H.eccent (φ u) = G.eccent u := by
  simp only [SimpleGraph.eccent_def]
  rw [← φ.surjective.iSup_comp]
  congr 1
  ext v
  exact φ.edist_eq u v

private lemma isVertexTransitive_eccent_eq {G : SimpleGraph V} (hG : G.IsVertexTransitive)
    (u v : V) : G.eccent u = G.eccent v := by
  obtain ⟨φ, rfl⟩ := hG u v
  exact (iso_eccent_eq φ u).symm

private lemma edist_le_one_of_isStepOrStay {G : SimpleGraph V} {u v : V}
    (h : G.IsStepOrStay u v) : G.edist u v ≤ 1 := by
  rcases h with rfl | hadj
  · simp
  · exact SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)

private lemma exists_edist_ge_of_le_eccent {G : SimpleGraph V} {u : V} {k : ℕ}
    (hk : ((k + 1 : ℕ) : ℕ∞) ≤ G.eccent u) :
    ∃ v : V, ((k + 1 : ℕ) : ℕ∞) ≤ G.edist u v := by
  by_contra hnone
  push Not at hnone
  have hle : ∀ v : V, G.edist u v ≤ (k : ℕ∞) := fun v ↦ by
    have hlt := hnone v
    rcases eq_or_ne (G.edist u v) ⊤ with htop | hne
    · rw [htop] at hlt
      exact False.elim ((not_lt_of_ge le_top) hlt)
    · have hfin : (G.edist u v).toNat < k + 1 := by
        rw [← Nat.cast_lt (α := ℕ∞), ENat.natCast_toNat hne]
        exact hlt
      rw [← ENat.natCast_toNat hne, Nat.cast_le]
      omega
  have hecc : G.eccent u ≤ (k : ℕ∞) := by
    rw [SimpleGraph.eccent_le_iff]
    exact hle
  have hcontra : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hk.trans hecc
  rw [Nat.cast_le] at hcontra
  omega

private lemma radiusCaptureNumber_le_radius_sub_one_aux (G : SimpleGraph V) :
    radiusCaptureNumber G ≤ G.radius - 1 := by
  by_cases hconn : G.Connected
  · have : Nonempty V := hconn.nonempty
    rcases eq_or_ne G.radius ⊤ with htop | hne
    · rw [htop]
      simp
    · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, (m : ℕ∞) = G.radius := ⟨G.radius.toNat, ENat.natCast_toNat hne⟩
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · have hrad0 : G.radius = 0 := by rw [← hm_eq, hm0, Nat.cast_zero]
        have hsub : Subsingleton V := (SimpleGraph.radius_eq_zero_iff.mp hrad0).2
        rw [radiusCaptureNumber_of_subsingleton, hrad0]
        simp
      · have hwin : IsRadiusCaptureWin G (m - 1) := by
          obtain ⟨v₀, hv₀⟩ := G.exists_eccent_eq_radius
          refine ⟨v₀, fun r₁ ↦ ?_⟩
          have hed : G.edist v₀ r₁ ≤ (m : ℕ∞) := by
            rw [hm_eq, ← hv₀]
            exact G.edist_le_eccent
          obtain ⟨p, hp⟩ := (hconn v₀ r₁).exists_walk_length_eq_edist
          rw [← hp, Nat.cast_le] at hed
          rcases le_or_gt p.length (m - 1) with hle | hgt
          · exact .caught (by rw [← hp, Nat.cast_le]; exact hle)
          · have hlen : p.length = m := by omega
            cases p with
            | nil => simp at hlen; omega
            | @cons _ w _ hadj q =>
              simp only [SimpleGraph.Walk.length_cons] at hlen
              refine .copWin (.of_adj hadj) ?_
              have hq : G.edist w r₁ ≤ (q.length : ℕ∞) := SimpleGraph.edist_le q
              refine hq.trans ?_
              rw [Nat.cast_le]
              omega
        have hle := radiusCaptureNumber_le_of_isRadiusCaptureWin hwin
        refine hle.trans_eq ?_
        rw [← hm_eq]
        cases m with
        | zero => omega
        | succ k => simp
  · rw [G.radius_eq_top_of_not_connected hconn]
    simp

/-- **Theorem**: if `G` is generously transitive, then
`radiusCaptureNumber G = G.radius - 1`. -/
theorem IsGenerouslyTransitive.radiusCaptureNumber_eq {G : SimpleGraph V}
    (hG : IsGenerouslyTransitive G) : radiusCaptureNumber G = G.radius - 1 := by
  refine le_antisymm (radiusCaptureNumber_le_radius_sub_one_aux G) ?_
  by_cases hconn : G.Connected
  · have hnot_win : ∀ k : ℕ, ((k + 1 : ℕ) : ℕ∞) < G.radius → ¬ IsRadiusCaptureWin G k := by
      intro k hk
      refine not_isRadiusCaptureWin_of_invariant
        (fun c r ↦ ((k + 2 : ℕ) : ℕ∞) ≤ G.edist c r) ?_ ?_ ?_
      · intro c₁
        have hk_ecc : ((k + 1 : ℕ) : ℕ∞) < G.eccent c₁ :=
          lt_of_lt_of_le hk G.radius_le_eccent
        have hk2 : ((k + 2 : ℕ) : ℕ∞) ≤ G.eccent c₁ := by
          rw [show ((k + 2 : ℕ) : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) + 1 by norm_cast]
          exact Order.add_one_le_of_lt hk_ecc
        exact exists_edist_ge_of_le_eccent hk2
      · intro c r hcr hle
        have hcontra : ((k + 2 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hcr.trans hle
        rw [Nat.cast_le] at hcontra
        omega
      · intro c r c' hcr hc'
        have htri : G.edist c r ≤ G.edist c c' + G.edist c' r := SimpleGraph.edist_triangle
        have hstep1 : G.edist c c' ≤ 1 := edist_le_one_of_isStepOrStay hc'
        have hk1 : ((k + 1 : ℕ) : ℕ∞) ≤ G.edist c' r := by
          have hsum : ((k + 2 : ℕ) : ℕ∞) ≤ 1 + G.edist c' r :=
            hcr.trans (htri.trans (add_le_add hstep1 le_rfl))
          rcases eq_or_ne (G.edist c' r) ⊤ with htop | hne
          · rw [htop]; exact le_top
          · rw [← ENat.natCast_toNat hne] at hsum ⊢
            rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ← Nat.cast_add, Nat.cast_le] at hsum
            rw [Nat.cast_le]
            omega
        refine ⟨fun hle ↦ ?_, ?_⟩
        · have hcontra : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hk1.trans hle
          rw [Nat.cast_le] at hcontra
          omega
        · by_cases hstay : ((k + 2 : ℕ) : ℕ∞) ≤ G.edist c' r
          · exact ⟨r, G.isStepOrStay_refl r, hstay⟩
          · have hne : c ≠ c' := by
              rintro rfl
              exact hstay hcr
            have hadj : G.Adj c c' := by
              rcases hc' with rfl | hadj
              · exact (hne rfl).elim
              · exact hadj
            obtain ⟨φ, hφc', hφr⟩ := hG c' r
            refine ⟨φ c, .of_adj ?_, ?_⟩
            · have : G.Adj (φ c') (φ c) := φ.map_adj_iff.mpr hadj.symm
              rwa [hφc'] at this
            · have heq : G.edist c' (φ c) = G.edist c r := by
                calc
                  G.edist c' (φ c) = G.edist (φ r) (φ c) := by rw [hφr]
                  _ = G.edist r c := φ.edist_eq r c
                  _ = G.edist c r := SimpleGraph.edist_comm
              rwa [heq]
    rcases eq_or_ne G.radius ⊤ with htop | hne
    · rw [htop]
      simp only [ENat.top_sub_one, top_le_iff]
      rw [radiusCaptureNumber_eq_top_iff]
      intro k
      exact hnot_win k (by rw [htop]; exact WithTop.coe_lt_top (k + 1))
    · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, (m : ℕ∞) = G.radius := ⟨G.radius.toNat, ENat.natCast_toNat hne⟩
      rw [← hm_eq]
      cases m with
      | zero => simp
      | succ n =>
        cases n with
        | zero => simp
        | succ k =>
          have hsub : (((k + 2 : ℕ) : ℕ∞) - 1) = ((k + 1 : ℕ) : ℕ∞) := by
            rw [← Nat.cast_one, ← ENat.natCast_sub]
            rfl
          rw [hsub, succ_le_radiusCaptureNumber_iff]
          exact hnot_win k (by rw [← hm_eq, Nat.cast_lt]; omega)
  · rw [radiusCaptureNumber_eq_top_of_not_connected hconn]
    exact le_top

end GenerouslyTransitive

/-! ### 2. Abelian Cayley Graphs and Distance-Transitive Graphs -/

section CayleyAndDistanceTransitive

/-- **Abelian Cayley graphs are generously transitive** (`main.tex:178`): for any commutative
group `M` and generator set `s : Set M`, the map `x ↦ u * v * x⁻¹` is an automorphism of
`mulCayley s` swapping `u` and `v`. -/
@[to_additive /-- **Abelian additive Cayley graphs are generously transitive** (`main.tex:178`):
for any additive commutative group `M` and generator set `s : Set M`, the map `x ↦ u + v - x` is
an automorphism of `addCayley s` swapping `u` and `v`. -/]
theorem isGenerouslyTransitive_mulCayley {M : Type*} [CommGroup M] (s : Set M) :
    IsGenerouslyTransitive (mulCayley s) := by
  intro u v
  refine ⟨
    { toFun := fun x ↦ u * v * x⁻¹
      invFun := fun x ↦ u * v * x⁻¹
      left_inv := fun x ↦ by
        simp [mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
      right_inv := fun x ↦ by
        simp [mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
      map_rel_iff' := by
        intro x y
        simp only [Equiv.coe_fn_mk, SimpleGraph.mulCayley_adj]
        have hne : u * v * x⁻¹ ≠ u * v * y⁻¹ ↔ x ≠ y := by simp
        have h1 : (u * v * x⁻¹)⁻¹ * (u * v * y⁻¹) = y⁻¹ * x := by
          simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
          exact mul_comm x y⁻¹
        have h2 : (u * v * y⁻¹)⁻¹ * (u * v * x⁻¹) = x⁻¹ * y := by
          simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
          exact mul_comm y x⁻¹
        rw [hne, h1, h2, or_comm] },
    ?_, ?_⟩
  · simp [mul_assoc]
  · simp [mul_comm u v, mul_assoc]

/-- **Corollary**: for every commutative group `M` and `s : Set M`,
`radiusCaptureNumber (mulCayley s) = (mulCayley s).radius - 1`. -/
@[to_additive /-- **Corollary, additive form**: for every additive
commutative group `M` and `s : Set M`,
`radiusCaptureNumber (addCayley s) = (addCayley s).radius - 1`. -/]
theorem radiusCaptureNumber_mulCayley {M : Type*} [CommGroup M] (s : Set M) :
    radiusCaptureNumber (mulCayley s) = (mulCayley s).radius - 1 :=
  (isGenerouslyTransitive_mulCayley s).radiusCaptureNumber_eq

/-- **Lemma**: every distance-transitive graph is generously
transitive. -/
theorem IsDistanceTransitive.isGenerouslyTransitive {V : Type*} {G : SimpleGraph V}
    (hG : G.IsDistanceTransitive) : IsGenerouslyTransitive G := by
  intro u v
  exact (SimpleGraph.isDistanceTransitive_def G).mp hG |>.2 SimpleGraph.edist_comm

/-- **Corollary**: every distance-transitive graph `G`
satisfies `radiusCaptureNumber G = G.radius - 1`. -/
theorem IsDistanceTransitive.radiusCaptureNumber_eq {V : Type*} {G : SimpleGraph V}
    (hG : G.IsDistanceTransitive) : radiusCaptureNumber G = G.radius - 1 :=
  (IsDistanceTransitive.isGenerouslyTransitive hG).radiusCaptureNumber_eq

end CayleyAndDistanceTransitive

/-! ### 3. Johnson Graphs and Generalized Johnson Graphs -/

section JohnsonAndGeneralizedJohnson

/-- The radius of the Johnson graph `johnsonGraph V k` for `k ≤ Fintype.card V` equals
`min k (Fintype.card V - k)`. -/
theorem radius_johnsonGraph {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    (johnsonGraph V k).radius = (min k (Fintype.card V - k) : ℕ) := by
  obtain ⟨s₀, -, hs₀⟩ := (Finset.univ : Finset V).exists_subset_card_eq (by simpa using hk)
  have : Nonempty {s : Finset V // s.card = k} := ⟨⟨s₀, hs₀⟩⟩
  have hdt : (johnsonGraph V k).IsDistanceTransitive :=
    SimpleGraph.isDistanceTransitive_johnsonGraph (V := V) hk
  have hvt : (johnsonGraph V k).IsVertexTransitive :=
    (IsDistanceTransitive.isGenerouslyTransitive hdt).isVertexTransitive
  have hecc : ∃ e, ∀ s : {s : Finset V // s.card = k}, (johnsonGraph V k).eccent s = e :=
    ⟨(johnsonGraph V k).eccent ⟨s₀, hs₀⟩,
      fun s ↦ isVertexTransitive_eccent_eq hvt s ⟨s₀, hs₀⟩⟩
  rw [SimpleGraph.radius_eq_ediam_iff.mpr hecc, SimpleGraph.ediam_johnsonGraph hk]

/-- When `2 * k ≤ Fintype.card V`, the Johnson graph `johnsonGraph V k` has radius `k`. -/
theorem radius_johnsonGraph_of_two_mul_le {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 2 * k ≤ Fintype.card V) :
    (johnsonGraph V k).radius = k := by
  have hk' : k ≤ Fintype.card V := by omega
  rw [radius_johnsonGraph hk', min_eq_left (by omega)]

/-- For any `k ≤ Fintype.card V`, `johnsonGraph V k` satisfies
`radiusCaptureNumber (johnsonGraph V k) = (johnsonGraph V k).radius - 1`. -/
theorem radiusCaptureNumber_johnsonGraph_eq_radius_sub_one {V : Type*} [Fintype V]
    [DecidableEq V] {k : ℕ} (hk : k ≤ Fintype.card V) :
    radiusCaptureNumber (johnsonGraph V k) = (johnsonGraph V k).radius - 1 :=
  IsDistanceTransitive.radiusCaptureNumber_eq
    (SimpleGraph.isDistanceTransitive_johnsonGraph (V := V) hk)

/-- **Corollary**: for `1 ≤ k` and `2 * k ≤ Fintype.card V`,
`radiusCaptureNumber (johnsonGraph V k) = ((k - 1 : ℕ) : ℕ∞)`. -/
theorem radiusCaptureNumber_johnsonGraph {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ Fintype.card V) :
    radiusCaptureNumber (johnsonGraph V k) = ((k - 1 : ℕ) : ℕ∞) := by
  rw [radiusCaptureNumber_johnsonGraph_eq_radius_sub_one (by omega),
    radius_johnsonGraph_of_two_mul_le hk2]
  cases k with
  | zero => omega
  | succ m => simp

/-- **Corollary, `Fin n` specialization**: for `1 ≤ k ≤ n / 2`,
`radiusCaptureNumber (johnsonGraph (Fin n) k) = ((k - 1 : ℕ) : ℕ∞)` and equals
`(johnsonGraph (Fin n) k).radius - 1`. -/
theorem radiusCaptureNumber_johnsonGraph_fin {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) :
    radiusCaptureNumber (johnsonGraph (Fin n) k) = ((k - 1 : ℕ) : ℕ∞) ∧
      radiusCaptureNumber (johnsonGraph (Fin n) k) = (johnsonGraph (Fin n) k).radius - 1 := by
  have hcard : 2 * k ≤ Fintype.card (Fin n) := by simpa using hk2
  exact ⟨radiusCaptureNumber_johnsonGraph hk1 hcard,
    radiusCaptureNumber_johnsonGraph_eq_radius_sub_one (by omega)⟩

/-- **Generalized Johnson graphs are generously transitive** (`main.tex:229–241`): for any finite
type `V` and integers `k, i : ℕ`, `generalizedJohnsonGraph V k i` is generously transitive. -/
theorem isGenerouslyTransitive_generalizedJohnsonGraph (V : Type*) [Finite V] [DecidableEq V]
    (k i : ℕ) : IsGenerouslyTransitive (generalizedJohnsonGraph V k i) := by
  intro A B
  exact SimpleGraph.exists_iso_generalizedJohnsonGraph_pair k i (by rw [Finset.inter_comm])

/-- **Theorem**: every finite generalized Johnson graph
`generalizedJohnsonGraph V k i` satisfies
`radiusCaptureNumber (generalizedJohnsonGraph V k i) = (generalizedJohnsonGraph V k i).radius - 1`.
-/
theorem radiusCaptureNumber_generalizedJohnsonGraph (V : Type*) [Finite V] [DecidableEq V]
    (k i : ℕ) :
    radiusCaptureNumber (generalizedJohnsonGraph V k i) =
      (generalizedJohnsonGraph V k i).radius - 1 :=
  (isGenerouslyTransitive_generalizedJohnsonGraph V k i).radiusCaptureNumber_eq

/-- Specialization of Theorem to Kneser graphs
`kneserGraph V k = generalizedJohnsonGraph V k 0`. -/
theorem radiusCaptureNumber_kneserGraph (V : Type*) [Finite V] (k : ℕ) :
    radiusCaptureNumber (kneserGraph V k) = (kneserGraph V k).radius - 1 := by
  classical
  rw [← SimpleGraph.generalizedJohnsonGraph_zero_right]
  exact radiusCaptureNumber_generalizedJohnsonGraph V k 0

end JohnsonAndGeneralizedJohnson

/-! ### 4. Distance-Extension Lower Bound (`l:distance`) -/

section DistanceLowerBound

/-- **Lemma, extended-distance form**: if `(i : ℕ∞) ≤ G.radius`, and every
pair `(x, y)` at extended distance `i` admits a neighbor `y'` of `y` at extended distance `i + 1`
from `x`, then `(i : ℕ∞) ≤ radiusCaptureNumber G`. -/
theorem le_radiusCaptureNumber_of_exists_adj_edist_succ {V : Type*} {G : SimpleGraph V}
    {i : ℕ} (hi : (i : ℕ∞) ≤ G.radius)
    (hstep : ∀ x y : V, G.edist x y = i → ∃ y' : V, G.Adj y y' ∧ G.edist x y' = i + 1) :
    (i : ℕ∞) ≤ radiusCaptureNumber G := by
  cases i with
  | zero => simp
  | succ m =>
    have hecc : ∀ c₁ : V, ((m + 2 : ℕ) : ℕ∞) ≤ G.eccent c₁ := by
      intro c₁
      by_contra hlt
      push Not at hlt
      have hle_rad : ((m + 1 : ℕ) : ℕ∞) ≤ G.eccent c₁ := hi.trans G.radius_le_eccent
      have hecc_eq : G.eccent c₁ = ((m + 1 : ℕ) : ℕ∞) := by
        rcases eq_or_ne (G.eccent c₁) ⊤ with htop | hne
        · rw [htop] at hlt
          exact False.elim ((not_lt_of_ge le_top) hlt)
        · obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℕ∞) = G.eccent c₁ :=
            ⟨(G.eccent c₁).toNat, ENat.natCast_toNat hne⟩
          rw [← ht] at hle_rad hlt ⊢
          rw [Nat.cast_lt] at hlt
          rw [Nat.cast_le] at hle_rad
          congr 1
          omega
      obtain ⟨y, hy⟩ := exists_edist_ge_of_le_eccent hle_rad
      have hed_eq : G.edist c₁ y = ((m + 1 : ℕ) : ℕ∞) :=
        le_antisymm (G.edist_le_eccent.trans_eq hecc_eq) hy
      obtain ⟨y', _, hy'⟩ := hstep c₁ y (by simpa [Nat.cast_add] using hed_eq)
      have hcontra : ((m + 2 : ℕ) : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) := by
        calc
          ((m + 2 : ℕ) : ℕ∞) = ((m + 1 : ℕ∞) + 1) := by norm_cast
          _ = G.edist c₁ y' := hy'.symm
          _ ≤ G.eccent c₁ := G.edist_le_eccent
          _ = ((m + 1 : ℕ) : ℕ∞) := hecc_eq
      rw [Nat.cast_le] at hcontra
      omega
    rw [succ_le_radiusCaptureNumber_iff]
    refine not_isRadiusCaptureWin_of_invariant
      (fun c r ↦ ((m + 2 : ℕ) : ℕ∞) ≤ G.edist c r) ?_ ?_ ?_
    · intro c₁
      exact exists_edist_ge_of_le_eccent (hecc c₁)
    · intro c r hcr hle
      have hcontra : ((m + 2 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := hcr.trans hle
      rw [Nat.cast_le] at hcontra
      omega
    · intro c r c' hcr hc'
      have htri : G.edist c r ≤ G.edist c c' + G.edist c' r := SimpleGraph.edist_triangle
      have hstep1 : G.edist c c' ≤ 1 := edist_le_one_of_isStepOrStay hc'
      have hm1 : ((m + 1 : ℕ) : ℕ∞) ≤ G.edist c' r := by
        have hsum : ((m + 2 : ℕ) : ℕ∞) ≤ 1 + G.edist c' r :=
          hcr.trans (htri.trans (add_le_add hstep1 le_rfl))
        rcases eq_or_ne (G.edist c' r) ⊤ with htop | hne
        · rw [htop]; exact le_top
        · rw [← ENat.natCast_toNat hne] at hsum ⊢
          rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ← Nat.cast_add, Nat.cast_le] at hsum
          rw [Nat.cast_le]
          omega
      refine ⟨fun hle ↦ ?_, ?_⟩
      · have hcontra : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := hm1.trans hle
        rw [Nat.cast_le] at hcontra
        omega
      · by_cases hstay : ((m + 2 : ℕ) : ℕ∞) ≤ G.edist c' r
        · exact ⟨r, G.isStepOrStay_refl r, hstay⟩
        · push Not at hstay
          have hne_top : G.edist c' r ≠ ⊤ := ne_top_of_lt hstay
          obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℕ∞) = G.edist c' r :=
            ⟨(G.edist c' r).toNat, ENat.natCast_toNat hne_top⟩
          have heq : G.edist c' r = ((m + 1 : ℕ) : ℕ∞) := by
            rw [← ht] at hm1 hstay ⊢
            rw [Nat.cast_le] at hm1
            rw [Nat.cast_lt] at hstay
            congr 1
            omega
          obtain ⟨r', hadj, hr'⟩ := hstep c' r (by simpa [Nat.cast_add] using heq)
          refine ⟨r', .of_adj hadj, ?_⟩
          have hr'2 : ((m + 2 : ℕ) : ℕ∞) = G.edist c' r' := by
            rw [hr']
            norm_cast
          exact hr'2.le

/-- **Lemma, finite-distance form**: if `G` is connected,
`(i : ℕ∞) ≤ G.radius`, and every pair `(x, y)` with `G.dist x y = i` admits `y'` adjacent to `y`
with `G.dist x y' = i + 1`, then `(i : ℕ∞) ≤ radiusCaptureNumber G`. -/
theorem le_radiusCaptureNumber_of_exists_adj_dist_succ {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {i : ℕ} (hi : (i : ℕ∞) ≤ G.radius)
    (hstep : ∀ x y : V, G.dist x y = i → ∃ y' : V, G.Adj y y' ∧ G.dist x y' = i + 1) :
    (i : ℕ∞) ≤ radiusCaptureNumber G := by
  refine le_radiusCaptureNumber_of_exists_adj_edist_succ hi fun x y hed ↦ ?_
  have hdist : G.dist x y = i := by
    rw [← (hG x y).coe_dist_eq_edist, Nat.cast_inj] at hed
    exact hed
  obtain ⟨y', hadj, hy'⟩ := hstep x y hdist
  refine ⟨y', hadj, ?_⟩
  rw [← (hG x y').coe_dist_eq_edist, hy', Nat.cast_add, Nat.cast_one]

end DistanceLowerBound

/-! ### 5. The Vertex-Transitive Cayley Counterexample `CubicVT[24,6]` -/

section CubicVT24_6

/-- Exact adjacency list of `CubicVT[24,6]` from `main.tex:314–350`. -/
private def cubicVT24_6Nbrs (u : Fin 24) : List ℕ :=
  match u.val with
  | 0 => [1, 2, 3]
  | 1 => [0, 20, 21]
  | 2 => [0, 18, 22]
  | 3 => [0, 19, 23]
  | 4 => [5, 16, 17]
  | 5 => [4, 8, 9]
  | 6 => [12, 13, 15]
  | 7 => [10, 11, 14]
  | 8 => [5, 11, 13]
  | 9 => [5, 10, 12]
  | 10 => [7, 9, 21]
  | 11 => [7, 8, 20]
  | 12 => [6, 9, 23]
  | 13 => [6, 8, 22]
  | 14 => [7, 22, 23]
  | 15 => [6, 18, 19]
  | 16 => [4, 19, 21]
  | 17 => [4, 18, 20]
  | 18 => [2, 15, 17]
  | 19 => [3, 15, 16]
  | 20 => [1, 11, 17]
  | 21 => [1, 10, 16]
  | 22 => [2, 13, 14]
  | _ => [3, 12, 14]

/-- The 36 undirected edges of `CubicVT[24,6]` matching lines 314–350 of `main.tex`. -/
def cubicVT24_6Edges : List (Fin 24 × Fin 24) :=
  [ (0, 1), (0, 2), (0, 3), (1, 20), (1, 21), (2, 18), (2, 22), (3, 19), (3, 23),
    (4, 5), (4, 16), (4, 17), (5, 8), (5, 9), (6, 12), (6, 13), (6, 15), (7, 10),
    (7, 11), (7, 14), (8, 11), (8, 13), (9, 10), (9, 12), (10, 21), (11, 20),
    (12, 23), (13, 22), (14, 22), (14, 23), (15, 18), (15, 19), (16, 19), (16, 21),
    (17, 18), (17, 20) ]

private def cubicVT24_6AdjBool (u v : Fin 24) : Bool :=
  v.val ∈ cubicVT24_6Nbrs u

private lemma cubicVT24_6AdjBool_irrefl : ∀ u : Fin 24, cubicVT24_6AdjBool u u = false := by
  decide

private lemma cubicVT24_6AdjBool_symm :
    ∀ u v : Fin 24, cubicVT24_6AdjBool u v = cubicVT24_6AdjBool v u := by
  decide

/-- The 24-vertex cubic vertex-transitive Cayley graph `CubicVT[24,6]` (`fig:graph-cd-rad-2`,
`main.tex:276–355`). -/
def cubicVT24_6 : SimpleGraph (Fin 24) where
  Adj u v := cubicVT24_6AdjBool u v = true
  symm := ⟨fun u v h ↦ by rwa [cubicVT24_6AdjBool_symm]⟩
  loopless := ⟨fun u h ↦ by
    rw [cubicVT24_6AdjBool_irrefl u] at h
    exact Bool.false_ne_true h⟩

/-- Adjacency characterization of `cubicVT24_6` via `cubicVT24_6Edges`. -/
@[simp, grind =]
theorem cubicVT24_6_adj (u v : Fin 24) :
    cubicVT24_6.Adj u v ↔ (u, v) ∈ cubicVT24_6Edges ∨ (v, u) ∈ cubicVT24_6Edges := by
  change cubicVT24_6AdjBool u v = true ↔ _
  revert u v
  decide

instance instDecidableRelCubicVT24_6Adj : DecidableRel cubicVT24_6.Adj :=
  fun u v ↦ decidable_of_iff
    ((u, v) ∈ cubicVT24_6Edges ∨ (v, u) ∈ cubicVT24_6Edges) (cubicVT24_6_adj u v).symm

/-- `cubicVT24_6` is cubic (3-regular). -/
theorem cubicVT24_6_isRegularOfDegree : cubicVT24_6.IsRegularOfDegree 3 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnf : cubicVT24_6.neighborFinset v =
      Finset.univ.filter (fun w : Fin 24 ↦ cubicVT24_6AdjBool v w = true) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hnf]
  revert v
  decide

private def permFromVec (t : Vector (Fin 24) 24) (x : Fin 24) : Fin 24 :=
  t[x.val]'(by omega)

private def aVec : Vector (Fin 24) 24 :=
  #v[1, 0, 20, 21, 15, 6, 5, 14, 13, 12, 23, 22, 9, 8, 7, 4, 19, 18, 17, 16, 2, 3, 11, 10]

private def bVec : Vector (Fin 24) 24 :=
  #v[2, 22, 18, 0, 12, 9, 16, 11, 5, 10, 7, 8, 21, 4, 20, 19, 23, 6, 15, 3, 13, 14, 17, 1]

private def bInvVec : Vector (Fin 24) 24 :=
  #v[3, 23, 0, 19, 13, 8, 17, 10, 11, 5, 9, 7, 4, 20, 21, 18, 6, 22, 2, 15, 14, 12, 1, 16]

private def aPermFn (x : Fin 24) : Fin 24 := permFromVec aVec x
private def bPermFn (x : Fin 24) : Fin 24 := permFromVec bVec x
private def bInvPermFn (x : Fin 24) : Fin 24 := permFromVec bInvVec x

private def aAut : cubicVT24_6 ≃g cubicVT24_6 where
  toFun := aPermFn
  invFun := aPermFn
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro u v
    change cubicVT24_6AdjBool (aPermFn u) (aPermFn v) = true ↔
      cubicVT24_6AdjBool u v = true
    revert u v
    decide

private def bAut : cubicVT24_6 ≃g cubicVT24_6 where
  toFun := bPermFn
  invFun := bInvPermFn
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro u v
    change cubicVT24_6AdjBool (bPermFn u) (bPermFn v) = true ↔
      cubicVT24_6AdjBool u v = true
    revert u v
    decide

private def regularAutAux : ℕ → (cubicVT24_6 ≃g cubicVT24_6)
  | 0 => 1
  | 1 => aAut
  | 2 => bAut
  | 3 => bAut⁻¹
  | 4 => aAut * (bAut * (bAut * bAut))
  | 5 => aAut * (bAut * (aAut * (bAut * bAut)))
  | 6 => bAut * (aAut * (bAut * bAut))
  | 7 => aAut * (bAut * (aAut * bAut⁻¹))
  | 8 => aAut * (bAut * (aAut * bAut))
  | 9 => aAut * (bAut⁻¹ * (aAut * bAut⁻¹))
  | 10 => aAut * (bAut⁻¹ * aAut)
  | 11 => aAut * (bAut * aAut)
  | 12 => bAut⁻¹ * (aAut * bAut⁻¹)
  | 13 => bAut * (aAut * bAut)
  | 14 => bAut * (aAut * bAut⁻¹)
  | 15 => bAut * (bAut * bAut)
  | 16 => aAut * (bAut⁻¹ * bAut⁻¹)
  | 17 => aAut * (bAut * bAut)
  | 18 => bAut * bAut
  | 19 => bAut⁻¹ * bAut⁻¹
  | 20 => aAut * bAut
  | 21 => aAut * bAut⁻¹
  | 22 => bAut * aAut
  | _ => bAut⁻¹ * aAut

private def regularAut (v : Fin 24) : cubicVT24_6 ≃g cubicVT24_6 :=
  regularAutAux v.val

private def regularFn (v x : Fin 24) : Fin 24 :=
  match v.val with
  | 0 => x
  | 1 => aPermFn x
  | 2 => bPermFn x
  | 3 => bInvPermFn x
  | 4 => aPermFn (bPermFn (bPermFn (bPermFn x)))
  | 5 => aPermFn (bPermFn (aPermFn (bPermFn (bPermFn x))))
  | 6 => bPermFn (aPermFn (bPermFn (bPermFn x)))
  | 7 => aPermFn (bPermFn (aPermFn (bInvPermFn x)))
  | 8 => aPermFn (bPermFn (aPermFn (bPermFn x)))
  | 9 => aPermFn (bInvPermFn (aPermFn (bInvPermFn x)))
  | 10 => aPermFn (bInvPermFn (aPermFn x))
  | 11 => aPermFn (bPermFn (aPermFn x))
  | 12 => bInvPermFn (aPermFn (bInvPermFn x))
  | 13 => bPermFn (aPermFn (bPermFn x))
  | 14 => bPermFn (aPermFn (bInvPermFn x))
  | 15 => bPermFn (bPermFn (bPermFn x))
  | 16 => aPermFn (bInvPermFn (bInvPermFn x))
  | 17 => aPermFn (bPermFn (bPermFn x))
  | 18 => bPermFn (bPermFn x)
  | 19 => bInvPermFn (bInvPermFn x)
  | 20 => aPermFn (bPermFn x)
  | 21 => aPermFn (bInvPermFn x)
  | 22 => bPermFn (aPermFn x)
  | _ => bInvPermFn (aPermFn x)

private lemma regularAut_apply (v x : Fin 24) : regularAut v x = regularFn v x := by
  fin_cases v <;> rfl

private lemma regularFn_zero : ∀ v : Fin 24, regularFn v 0 = v := by
  decide

private lemma regularAut_zero (v : Fin 24) : regularAut v 0 = v := by
  rw [regularAut_apply, regularFn_zero]

private lemma regularFn_a_mul :
    ∀ v x : Fin 24, aPermFn (regularFn v x) = regularFn (aPermFn v) x := by
  decide

private lemma regularFn_b_mul :
    ∀ v x : Fin 24, bPermFn (regularFn v x) = regularFn (bPermFn v) x := by
  decide

private lemma regularAut_mem_closure (v : Fin 24) :
    regularAut v ∈ Subgroup.closure ({aAut, bAut} : Set (cubicVT24_6 ≃g cubicVT24_6)) := by
  let H := Subgroup.closure ({aAut, bAut} : Set (cubicVT24_6 ≃g cubicVT24_6))
  have ha : aAut ∈ H := Subgroup.subset_closure (by simp)
  have hb : bAut ∈ H := Subgroup.subset_closure (by simp)
  have hbi : bAut⁻¹ ∈ H := H.inv_mem hb
  fin_cases v <;>
    simp only [regularAut, regularAutAux] <;>
    repeat first | exact H.one_mem | exact ha | exact hb | exact hbi | apply H.mul_mem

private lemma mem_closure_eq_regularAut {g : cubicVT24_6 ≃g cubicVT24_6}
    (hg : g ∈ Subgroup.closure ({aAut, bAut} : Set (cubicVT24_6 ≃g cubicVT24_6))) :
    g = regularAut (g 0) := by
  have hK : ∀ v : Fin 24, g * regularAut v = regularAut (g v) := by
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · intro v
        apply RelIso.ext
        intro y
        simp only [RelIso.mul_apply, regularAut_apply]
        exact regularFn_a_mul v y
      · intro v
        apply RelIso.ext
        intro y
        simp only [RelIso.mul_apply, regularAut_apply]
        exact regularFn_b_mul v y
    | one =>
      intro v
      simp
    | mul x y _ _ ihx ihy =>
      intro v
      rw [mul_assoc, ihy v, ihx (y v)]
      rfl
    | inv x _ ihx =>
      intro v
      have hx : x * regularAut (x⁻¹ v) = regularAut v := by
        rw [ihx (x⁻¹ v)]
        simp
      exact inv_mul_eq_iff_eq_mul.mpr hx.symm
  simpa [regularAut, regularAutAux] using hK 0

/-- `cubicVT24_6` is vertex-transitive. -/
theorem cubicVT24_6_isVertexTransitive : cubicVT24_6.IsVertexTransitive := by
  rw [SimpleGraph.isVertexTransitive_iff]
  intro u v
  refine ⟨regularAut v * (regularAut u)⁻¹, ?_⟩
  have hu : (regularAut v * (regularAut u)⁻¹) (regularAut u 0) = v := by
    rw [← RelIso.mul_apply, mul_assoc, inv_mul_cancel, mul_one, regularAut_zero]
  rwa [regularAut_zero] at hu

/-- `cubicVT24_6` is isomorphic to a Cayley graph `mulCayley S` over a regular 24-element
subgroup `H ≤ (cubicVT24_6 ≃g cubicVT24_6)`. -/
theorem cubicVT24_6_exists_subgroup_mulCayley_iso :
    ∃ (H : Subgroup (cubicVT24_6 ≃g cubicVT24_6)) (S : Set H),
      Nonempty (mulCayley S ≃g cubicVT24_6) := by
  let H : Subgroup (cubicVT24_6 ≃g cubicVT24_6) := Subgroup.closure {aAut, bAut}
  let S : Set H := {s : H | cubicVT24_6.Adj 0 (s.1 0)}
  refine ⟨H, S, ⟨?_⟩⟩
  refine
    { toEquiv :=
        { toFun := fun g ↦ g.1 0
          invFun := fun v ↦ ⟨regularAut v, regularAut_mem_closure v⟩
          left_inv := fun g ↦ Subtype.ext (mem_closure_eq_regularAut g.2).symm
          right_inv := fun v ↦ regularAut_zero v }
      map_rel_iff' := ?_ }
  intro g₁ g₂
  have hshift : cubicVT24_6.Adj (g₁.1 0) (g₂.1 0) ↔ (g₁⁻¹ * g₂) ∈ S := by
    have h1 : cubicVT24_6.Adj (g₁.1⁻¹ (g₁.1 0)) (g₁.1⁻¹ (g₂.1 0)) ↔
        cubicVT24_6.Adj (g₁.1 0) (g₂.1 0) := g₁.1⁻¹.map_rel_iff
    have h2 : g₁.1⁻¹ (g₁.1 0) = 0 := by simp
    have h3 : g₁.1⁻¹ (g₂.1 0) = (g₁⁻¹ * g₂).1 0 := rfl
    rw [h2, h3] at h1
    exact h1.symm
  have hshift' : cubicVT24_6.Adj (g₂.1 0) (g₁.1 0) ↔ (g₂⁻¹ * g₁) ∈ S := by
    have h1 : cubicVT24_6.Adj (g₂.1⁻¹ (g₂.1 0)) (g₂.1⁻¹ (g₁.1 0)) ↔
        cubicVT24_6.Adj (g₂.1 0) (g₁.1 0) := g₂.1⁻¹.map_rel_iff
    have h2 : g₂.1⁻¹ (g₂.1 0) = 0 := by simp
    have h3 : g₂.1⁻¹ (g₁.1 0) = (g₂⁻¹ * g₁).1 0 := rfl
    rw [h2, h3] at h1
    exact h1.symm
  simp only [Equiv.coe_fn_mk, SimpleGraph.mulCayley_adj]
  refine ⟨fun hadj ↦ ⟨?_, Or.inl (hshift.mp hadj)⟩, fun ⟨_, hmem⟩ ↦ ?_⟩
  · intro heq
    rw [heq] at hadj
    exact hadj.ne rfl
  · rcases hmem with hm | hm
    · exact hshift.mpr hm
    · exact (hshift'.mpr hm).symm

/-- `cubicVT24_6` is isomorphic to a Cayley graph `mulCayley S` over a finite subgroup
`H ≤ Equiv.Perm (Fin 24)`. -/
theorem cubicVT24_6_exists_permSubgroup_mulCayley_iso :
    ∃ (H : Subgroup (Equiv.Perm (Fin 24))) (S : Set H),
      Nonempty (mulCayley S ≃g cubicVT24_6) := by
  obtain ⟨H, S, ⟨φ⟩⟩ := cubicVT24_6_exists_subgroup_mulCayley_iso
  let toPerm : (cubicVT24_6 ≃g cubicVT24_6) →* Equiv.Perm (Fin 24) :=
    { toFun := fun f ↦ f.toEquiv
      map_one' := Equiv.ext fun _ ↦ rfl
      map_mul' := fun _ _ ↦ Equiv.ext fun _ ↦ rfl }
  have hinj : Function.Injective toPerm := fun f g h ↦ by
    apply RelIso.ext
    intro x
    exact DFunLike.congr_fun h x
  let H' : Subgroup (Equiv.Perm (Fin 24)) := H.map toPerm
  let e : H ≃* H' := H.equivMapOfInjective toPerm hinj
  let S' : Set H' := e '' S
  have hiso : mulCayley S' ≃g mulCayley S :=
    { toEquiv :=
        { toFun := e.symm
          invFun := e
          left_inv := e.apply_symm_apply
          right_inv := e.symm_apply_apply }
      map_rel_iff' := by
        intro x y
        simp only [Equiv.coe_fn_mk, SimpleGraph.mulCayley_adj, EmbeddingLike.apply_eq_iff_eq,
          ne_eq, S', Set.mem_image]
        have hmul : ∀ u v : H', (∃ z ∈ S, e z = u⁻¹ * v) ↔ (e.symm u)⁻¹ * e.symm v ∈ S := by
          intro u v
          refine ⟨fun ⟨z, hz, hez⟩ ↦ ?_, fun hm ↦ ⟨(e.symm u)⁻¹ * e.symm v, hm, ?_⟩⟩
          · rw [← map_inv, ← map_mul, ← hez, e.symm_apply_apply]
            exact hz
          · simp
        rw [hmul x y, hmul y x] }
  exact ⟨H', S', ⟨hiso.trans φ⟩⟩

private def layer0 (v : Fin 24) : ℕ :=
  match v.val with
  | 0 => 0
  | 1 | 2 | 3 => 1
  | 18 | 19 | 20 | 21 | 22 | 23 => 2
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => 3
  | 4 | 6 | 7 | 8 | 9 => 4
  | _ => 5

private lemma layer0_lipschitz :
    ∀ u v : Fin 24, cubicVT24_6AdjBool u v = true → layer0 v ≤ layer0 u + 1 := by
  decide

private lemma layer0_pred :
    ∀ v : Fin 24, 0 < layer0 v →
      ∃ u : Fin 24, cubicVT24_6AdjBool u v = true ∧ layer0 u + 1 = layer0 v := by
  decide

private lemma layer0_le_walk_length :
    ∀ {u v : Fin 24} (p : cubicVT24_6.Walk u v), layer0 v ≤ layer0 u + p.length := by
  intro u v p
  induction p with
  | nil => simp
  | @cons a b c hadj _ ih =>
    have hadjb : cubicVT24_6AdjBool a b = true := hadj
    have hstep := layer0_lipschitz a b hadjb
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma exists_walk_zero_layer0 :
    ∀ k (v : Fin 24), layer0 v = k → ∃ p : cubicVT24_6.Walk 0 v, p.length = k := by
  intro k
  induction k with
  | zero =>
    intro v hv
    have hv0 : v = 0 := by revert v hv; decide
    subst hv0
    exact ⟨.nil, rfl⟩
  | succ m ih =>
    intro v hv
    obtain ⟨u, hadjb, hu⟩ := layer0_pred v (by rw [hv]; exact Nat.succ_pos m)
    have hu_eq : layer0 u = m := by omega
    obtain ⟨q, hq⟩ := ih u hu_eq
    have hadj : cubicVT24_6.Adj u v := hadjb
    exact ⟨q.concat hadj, by simp [hq]⟩

private lemma cubicVT24_6_dist_zero (v : Fin 24) : cubicVT24_6.dist 0 v = layer0 v := by
  obtain ⟨p, hp⟩ := exists_walk_zero_layer0 (layer0 v) v rfl
  have hreach : cubicVT24_6.Reachable 0 v := ⟨p⟩
  have hle : cubicVT24_6.dist 0 v ≤ layer0 v := (SimpleGraph.dist_le p).trans_eq hp
  have hge : layer0 v ≤ cubicVT24_6.dist 0 v := by
    obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
    have hq0 := layer0_le_walk_length q
    change layer0 v ≤ layer0 0 + q.length at hq0
    rw [show layer0 0 = 0 from rfl, zero_add, hq] at hq0
    exact hq0
  exact le_antisymm hle hge

/-- `cubicVT24_6` is connected. -/
theorem cubicVT24_6_connected : cubicVT24_6.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  obtain ⟨p, _⟩ := exists_walk_zero_layer0 (layer0 v) v rfl
  exact ⟨p⟩

private lemma cubicVT24_6_edist_zero (v : Fin 24) :
    cubicVT24_6.edist 0 v = (layer0 v : ℕ∞) := by
  rw [← (cubicVT24_6_connected 0 v).coe_dist_eq_edist, cubicVT24_6_dist_zero]

private lemma cubicVT24_6_eccent_zero : cubicVT24_6.eccent 0 = 5 := by
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.eccent_le_iff]
    intro v
    rw [cubicVT24_6_edist_zero, show (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) from rfl, Nat.cast_le]
    revert v
    decide
  · have h5 : cubicVT24_6.edist 0 5 = 5 := by
      rw [cubicVT24_6_edist_zero]
      rfl
    exact h5 ▸ SimpleGraph.edist_le_eccent

/-- Every vertex of `cubicVT24_6` has eccentricity `5`. -/
theorem cubicVT24_6_eccent (v : Fin 24) : cubicVT24_6.eccent v = 5 := by
  rw [isVertexTransitive_eccent_eq cubicVT24_6_isVertexTransitive v 0, cubicVT24_6_eccent_zero]

/-- For every vertex `v` of `cubicVT24_6`, there is a unique antipode `u` with
`cubicVT24_6.dist v u = 5`. -/
theorem cubicVT24_6_existsUnique_antipode (v : Fin 24) :
    ∃! u : Fin 24, cubicVT24_6.dist v u = 5 := by
  obtain ⟨φ, hφ⟩ := cubicVT24_6_isVertexTransitive 0 v
  refine ⟨φ 5, ?_, ?_⟩
  · change cubicVT24_6.dist v (φ 5) = 5
    have h5 : cubicVT24_6.dist 0 5 = 5 := by rw [cubicVT24_6_dist_zero]; rfl
    rw [← hφ, φ.dist_eq 0 5, h5]
  · intro u hu
    have h0u : cubicVT24_6.dist 0 (φ.symm u) = 5 := by
      rw [← φ.dist_eq 0 (φ.symm u), φ.apply_symm_apply, hφ, hu]
    rw [cubicVT24_6_dist_zero] at h0u
    have heq5 : φ.symm u = 5 := by
      have : ∀ w : Fin 24, layer0 w = 5 → w = 5 := by decide
      exact this _ h0u
    rw [← heq5, φ.apply_symm_apply]

/-- `cubicVT24_6` has radius `5`. -/
theorem cubicVT24_6_radius : cubicVT24_6.radius = 5 := by
  refine le_antisymm ?_ ?_
  · exact SimpleGraph.radius_le_eccent.trans_eq cubicVT24_6_eccent_zero
  · rw [SimpleGraph.radius_eq_iInf_iSup_edist]
    refine le_iInf fun v ↦ ?_
    simpa [SimpleGraph.eccent_def] using (cubicVT24_6_eccent v).ge

private lemma cubicVT24_6_dist_walk3 {u a b v : Fin 24}
    (h1 : cubicVT24_6.Adj u a) (h2 : cubicVT24_6.Adj a b)
    (h3 : cubicVT24_6.Adj b v) :
    cubicVT24_6.edist u v ≤ 3 :=
  (SimpleGraph.edist_le (.cons h1 (.cons h2 (.cons h3 .nil)))).trans_eq
    (by simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]; norm_num)

/-- The cop has a winning strategy with capture radius `3` on `cubicVT24_6`. -/
theorem cubicVT24_6_isRadiusCaptureWin_three : IsRadiusCaptureWin cubicVT24_6 3 := by
  refine ⟨0, fun r₁ ↦ ?_⟩
  by_cases hr5 : r₁ = 5
  · subst hr5
    refine .step (.of_adj (show cubicVT24_6.Adj 0 1 by decide)) fun r₂ hr₂ ↦ ?_
    rcases hr₂ with rfl | hadj
    · refine .copWin (.of_adj (show cubicVT24_6.Adj 1 20 by decide)) ?_
      exact cubicVT24_6_dist_walk3 (a := 17) (b := 4) (by decide) (by decide) (by decide)
    · have hadjb : cubicVT24_6AdjBool 5 r₂ = true := hadj
      have hr2_mem : r₂ = 4 ∨ r₂ = 8 ∨ r₂ = 9 := by revert r₂ hadjb; decide
      refine .caught ?_
      rcases hr2_mem with rfl | rfl | rfl
      · exact cubicVT24_6_dist_walk3 (a := 20) (b := 17) (by decide) (by decide) (by decide)
      · exact cubicVT24_6_dist_walk3 (a := 20) (b := 11) (by decide) (by decide) (by decide)
      · exact cubicVT24_6_dist_walk3 (a := 21) (b := 10) (by decide) (by decide) (by decide)
  · have hle4 : layer0 r₁ ≤ 4 := by revert r₁ hr5; decide
    rcases le_or_gt (layer0 r₁) 3 with hle3 | h4
    · refine .caught ?_
      rw [cubicVT24_6_edist_zero]
      exact Nat.cast_le.mpr hle3
    · have hl4 : layer0 r₁ = 4 := by omega
      obtain ⟨p, hp⟩ := exists_walk_zero_layer0 4 r₁ hl4
      cases p with
      | nil => simp at hp
      | @cons _ c' _ hadj q =>
        simp only [SimpleGraph.Walk.length_cons] at hp
        refine .copWin (.of_adj hadj) ?_
        have hq : cubicVT24_6.edist c' r₁ ≤ (q.length : ℕ∞) := SimpleGraph.edist_le q
        exact hq.trans (Nat.cast_le.mpr (by omega))

/-- The radius capture number of `cubicVT24_6` equals `3`. -/
theorem cubicVT24_6_radiusCaptureNumber : radiusCaptureNumber cubicVT24_6 = 3 := by
  refine le_antisymm (radiusCaptureNumber_le_of_isRadiusCaptureWin
    cubicVT24_6_isRadiusCaptureWin_three) ?_
  refine le_radiusCaptureNumber_of_exists_adj_dist_succ cubicVT24_6_connected (i := 3)
    (by rw [cubicVT24_6_radius]; exact by decide) fun x y hdist ↦ ?_
  obtain ⟨φ, hφ⟩ := cubicVT24_6_isVertexTransitive x 0
  have h0y : layer0 (φ y) = 3 := by
    rw [← cubicVT24_6_dist_zero (φ y), ← hφ, φ.dist_eq, hdist]
  have hlayer3_step : ∀ z : Fin 24, layer0 z = 3 →
      ∃ w : Fin 24, cubicVT24_6AdjBool z w = true ∧ layer0 w = 4 := by
    decide
  obtain ⟨w, hadjb, hw⟩ := hlayer3_step (φ y) h0y
  refine ⟨φ.symm w, ?_, ?_⟩
  · have hadj : cubicVT24_6.Adj (φ y) w := hadjb
    simpa using φ.symm.map_adj_iff.mpr hadj
  · have h0w : cubicVT24_6.dist 0 w = 4 := by rw [cubicVT24_6_dist_zero, hw]
    rw [← φ.dist_eq, hφ, φ.apply_symm_apply, h0w]

/-- `cubicVT24_6` achieves `radiusCaptureNumber cubicVT24_6 = cubicVT24_6.radius - 2`. -/
theorem cubicVT24_6_radiusCaptureNumber_eq_radius_sub_two :
    radiusCaptureNumber cubicVT24_6 = cubicVT24_6.radius - 2 := by
  rw [cubicVT24_6_radiusCaptureNumber, cubicVT24_6_radius]
  rfl

/-- There exists a connected cubic vertex-transitive Cayley graph `G` with `G.radius = 5` and
`radiusCaptureNumber G = G.radius - 2` (refuting equality in Theorem `\label{thm:boundRad}` for
general vertex-transitive and Cayley graphs). -/
theorem exists_connected_cubic_cayley_radiusCaptureNumber_eq_radius_sub_two :
    ∃ (G : SimpleGraph (Fin 24)) (_ : G.LocallyFinite),
      G.Connected ∧
      G.IsRegularOfDegree 3 ∧
      G.IsVertexTransitive ∧
      (∃ (H : Subgroup (G ≃g G)) (S : Set H), Nonempty (mulCayley S ≃g G)) ∧
      G.radius = 5 ∧
      radiusCaptureNumber G = G.radius - 2 :=
  ⟨cubicVT24_6, inferInstance, cubicVT24_6_connected, cubicVT24_6_isRegularOfDegree,
    cubicVT24_6_isVertexTransitive, cubicVT24_6_exists_subgroup_mulCayley_iso,
    cubicVT24_6_radius, cubicVT24_6_radiusCaptureNumber_eq_radius_sub_two⟩

end CubicVT24_6

end Papers.arxiv_2502_10136
