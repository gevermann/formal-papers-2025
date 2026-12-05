module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Fabio Fagnani, and Anton
   Proskurnikov, "Wisdom of Crowds Through Myopic Self-Confidence Adaptation", arXiv:2506.18195
   (2025-06-22, centrality-game-main.tex), https://arxiv.org/abs/2506.18195.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Probability.MarkovChain.FiniteMixing

/-!
# Graph-Theoretic Conventions, Restricted Digraphs, and Aperiodicity

Formalization of the directed-graph conventions from Section 1 (`\label{sec:notation}`,
lines 184–209) of Como, Fagnani, and Proskurnikov, *Wisdom of Crowds Through Myopic Self-Confidence
Adaptation* (`arXiv:2506.18195`, `centrality-game-main.tex`):

* `Papers.arxiv_2506_18195.IsKRegular`: `k`-regularity of a finite digraph (`inDegree = k` and
  `outDegree = k`).
* `Papers.arxiv_2506_18195.IsWalk`, `Papers.arxiv_2506_18195.IsPath`,
  `Papers.arxiv_2506_18195.IsCycle`:
  list-based walks, simple paths, and simple cycles, with walk-to-path shortcutting.
* `Papers.arxiv_2506_18195.IsAperiodicDigraph`,
  `Papers.arxiv_2506_18195.isAperiodic_iff_isAperiodicDigraph`:
  cycle-length GCD aperiodicity and its equivalence with `Matrix.IsAperiodic` for irreducible
  nonnegative matrices.
* `Papers.arxiv_2506_18195.restrictedDigraph`, `Papers.arxiv_2506_18195.IsDirectedRing`:
  the induced path-bypass digraph `G[S]` avoiding intermediate nodes in `S`, preservation of strong
  connectivity and symmetry, and impossibility of symmetric `1`-regular strongly connected
  loopless digraphs on `≥ 3` vertices.

## Source correspondence

* Section 1 (`\label{sec:notation}`, lines 193–209):
  `IsKRegular`, `IsWalk`, `IsPath`, `IsCycle`, `IsAperiodicDigraph`, `restrictedDigraph`,
  `IsDirectedRing`, `isAperiodic_iff_isAperiodicDigraph`.
* Section 4 (`\label{theo:other-Nash}`, `\label{coro:undirected}` support):
  `restrictedDigraph_isStronglyConnected`, `restrictedDigraph_isSymmetric`,
  `not_isDirectedRing_of_isLoopless_of_isSymmetric_of_three_le_card`.

## Formalization Notes

Line 197 of `centrality-game-main.tex` prints $d_i^+ = |\{j \in \mathcal{V} : (j, i) \in
\mathcal{E}\}|$ for out-degree; we use the standard `Digraph.outDegree` (`|\{j : (i, j) ∈ E\}|`).
-/

@[expose] public section

open Matrix Relation

namespace Papers.arxiv_2506_18195

variable {V : Type*}

/-- A finite digraph `D` is `k`-regular if every vertex has in-degree and out-degree `k`. -/
def IsKRegular [Fintype V] (D : Digraph V) (k : ℕ) : Prop :=
  ∀ i : V, D.inDegree i = k ∧ D.outDegree i = k

theorem isKRegular_def [Fintype V] (D : Digraph V) (k : ℕ) :
    IsKRegular D k = ∀ i : V, D.inDegree i = k ∧ D.outDegree i = k := rfl

@[simp, grind =] theorem isKRegular_iff [Fintype V] (D : Digraph V) (k : ℕ) :
    IsKRegular D k ↔ ∀ i : V, D.inDegree i = k ∧ D.outDegree i = k := Iff.rfl

/-- A walk of length `γ.length - 1` in `D` as a nonempty list of consecutively adjacent vertices. -/
def IsWalk (D : Digraph V) (γ : List V) : Prop :=
  1 ≤ γ.length ∧ γ.IsChain D.Adj

theorem isWalk_def (D : Digraph V) (γ : List V) :
    IsWalk D γ = (1 ≤ γ.length ∧ γ.IsChain D.Adj) := rfl

@[simp, grind =] theorem isWalk_iff (D : Digraph V) (γ : List V) :
    IsWalk D γ ↔ 1 ≤ γ.length ∧ γ.IsChain D.Adj := Iff.rfl

/-- A walk in `D` is a path if all vertices are pairwise distinct except possibly its endpoints. -/
def IsPath (D : Digraph V) (γ : List V) : Prop :=
  IsWalk D γ ∧ ∀ h k (hh : h < k) (hk : k < γ.length),
    γ[h]'(by omega) = γ[k]'hk → h = 0 ∧ k + 1 = γ.length

theorem isPath_def (D : Digraph V) (γ : List V) :
    IsPath D γ = (IsWalk D γ ∧ ∀ h k (hh : h < k) (hk : k < γ.length),
      γ[h]'(by omega) = γ[k]'hk → h = 0 ∧ k + 1 = γ.length) := rfl

/-- A cycle in `D` is a positive-length path whose initial and terminal vertices coincide. -/
def IsCycle (D : Digraph V) (γ : List V) : Prop :=
  IsPath D γ ∧ 2 ≤ γ.length ∧ γ.head? = γ.getLast?

theorem isCycle_def (D : Digraph V) (γ : List V) :
    IsCycle D γ = (IsPath D γ ∧ 2 ≤ γ.length ∧ γ.head? = γ.getLast?) := rfl

/-- A digraph `D` is aperiodic if the greatest common divisor of all its cycle lengths is `1`. -/
noncomputable def IsAperiodicDigraph (D : Digraph V) : Prop :=
  Nat.setGcd {l : ℕ | ∃ γ : List V, IsCycle D γ ∧ γ.length = l + 1} = 1

theorem isAperiodicDigraph_def (D : Digraph V) :
    IsAperiodicDigraph D =
      (Nat.setGcd {l : ℕ | ∃ γ : List V, IsCycle D γ ∧ γ.length = l + 1} = 1) := rfl

/-- Given `D` and `S : Set V`, the restricted digraph `D[S]` has an arc `i → j` (`i ≠ j`) iff a
path in `D` joins `i` to `j` without passing through any intermediate node in `S`. -/
def restrictedDigraph (D : Digraph V) (S : Set V) : Digraph S where
  Adj i j := i ≠ j ∧ ∃ γ : List V, IsPath D γ ∧ γ.head? = some i.1 ∧
    γ.getLast? = some j.1 ∧ ∀ m (_ : 0 < m) (hm' : m + 1 < γ.length), (γ[m]'(by omega)) ∉ S

theorem restrictedDigraph_def (D : Digraph V) (S : Set V) :
    restrictedDigraph D S = ⟨fun i j ↦ i ≠ j ∧ ∃ γ : List V, IsPath D γ ∧
      γ.head? = some i.1 ∧ γ.getLast? = some j.1 ∧
      ∀ m (_ : 0 < m) (hm' : m + 1 < γ.length), (γ[m]'(by omega)) ∉ S⟩ := rfl

@[simp, grind =] theorem restrictedDigraph_adj (D : Digraph V) (S : Set V) (i j : S) :
    (restrictedDigraph D S).Adj i j ↔ i ≠ j ∧ ∃ γ : List V, IsPath D γ ∧
      γ.head? = some i.1 ∧ γ.getLast? = some j.1 ∧
      ∀ m (_ : 0 < m) (hm' : m + 1 < γ.length), (γ[m]'(by omega)) ∉ S := Iff.rfl

/-- A directed ring is a `1`-regular strongly connected digraph. -/
def IsDirectedRing [Fintype V] (D : Digraph V) : Prop :=
  IsKRegular D 1 ∧ D.IsStronglyConnected

theorem isDirectedRing_def [Fintype V] (D : Digraph V) :
    IsDirectedRing D = (IsKRegular D 1 ∧ D.IsStronglyConnected) := rfl

@[simp, grind =] theorem isDirectedRing_iff [Fintype V] (D : Digraph V) :
    IsDirectedRing D ↔ IsKRegular D 1 ∧ D.IsStronglyConnected := Iff.rfl

/-! #### Walk-to-path shortcutting and cycle decomposition helpers -/

private lemma isChain_take {r : V → V → Prop} {l : List V} (h : l.IsChain r) (n : ℕ) :
    (l.take n).IsChain r := by
  induction l generalizing n with
  | nil => simp
  | cons a t ih =>
    cases n with
    | zero => simp
    | succ n =>
      cases t with
      | nil => simp
      | cons b t' =>
        cases n with
        | zero => simp
        | succ n' =>
          simp only [List.take_succ_cons, List.isChain_cons_cons] at h ⊢
          exact ⟨h.1, ih h.2 (n' + 1)⟩

private lemma isChain_drop {r : V → V → Prop} {l : List V} (h : l.IsChain r) (n : ℕ) :
    (l.drop n).IsChain r := by
  induction l generalizing n with
  | nil => simp
  | cons a t ih =>
    cases n with
    | zero => simpa using h
    | succ n => exact ih h.tail n

private lemma getLast?_take_of_pos_le {l : List V} {a : ℕ} (ha0 : 0 < a) (hal : a ≤ l.length) :
    (l.take a).getLast? = some (l[a - 1]'(by omega)) := by
  rw [List.getLast?_take, ite_eq_right ha0.ne', List.getElem?_eq_getElem (by omega)]
  rfl

private lemma isChain_splice {r : V → V → Prop} {l : List V} (h : l.IsChain r) {a b : ℕ}
    (hab : a < b) (hb : b < l.length) (heq : l[a]'(by omega) = l[b]'hb) :
    ((l.take a) ++ (l.drop b)).IsChain r := by
  have h1 : (l.take a).IsChain r := isChain_take h a
  have h2 : (l.drop b).IsChain r := isChain_drop h b
  refine List.IsChain.append h1 h2 fun x hx y hy ↦ ?_
  have hne : l.take a ≠ [] := fun hnil ↦ by simp [hnil] at hx
  have ha0 : 0 < a := by
    by_contra h0
    have ha' : a = 0 := by omega
    subst ha'
    simp at hne
  have hgl : (l.take a).getLast? = some (l[a - 1]'(by omega)) :=
    getLast?_take_of_pos_le ha0 (by omega)
  have hlast : x = l[a - 1]'(by omega) := Option.some.inj (hx.symm.trans hgl)
  have hhd : (l.drop b).head? = some (l[b]'hb) := by
    rw [List.head?_drop, List.getElem?_eq_getElem hb]
  have hhead : y = l[b]'hb := Option.some.inj (hy.symm.trans hhd)
  subst hlast hhead
  rw [← heq]
  have hstep := List.isChain_iff_getElem.mp h (a - 1) (by omega)
  simpa [Nat.sub_add_cancel ha0] using hstep

private lemma head?_splice {l : List V} {a b : ℕ} (hab : a ≤ b) (hb : b < l.length) :
    ((l.take a) ++ (l.drop b)).head? = if a = 0 then some (l[b]'hb) else l.head? := by
  split_ifs with h0
  · subst h0; simp [List.head?_drop, List.getElem?_eq_getElem hb]
  · rw [List.head?_append_of_ne_nil]
    · cases l with
      | nil => simp at hb
      | cons x xs =>
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        simp
    · intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_take, List.length_nil,
        Nat.min_eq_left (by omega : a ≤ l.length)] at hlen
      omega

private lemma getLast?_splice {l : List V} {a b : ℕ} (hb : b < l.length) :
    ((l.take a) ++ (l.drop b)).getLast? = l.getLast? := by
  have hne : l.drop b ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_drop, List.length_nil] at hlen
    omega
  rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_drop, ite_eq_right (by omega)]

/-- Every walk in `D` between two vertices `i` and `j` contains a path subwalk from `i` to `j`
whose internal vertices avoid `S` whenever the original walk's internal vertices do. -/
theorem exists_isPath_of_isWalk {D : Digraph V} {S : Set V} :
    ∀ (n : ℕ) (γ : List V), γ.length = n → IsWalk D γ →
      (∀ m (_ : 0 < m) (hm' : m + 1 < γ.length), (γ[m]'(by omega)) ∉ S) →
      ∃ γ' : List V, IsPath D γ' ∧ γ'.head? = γ.head? ∧ γ'.getLast? = γ.getLast? ∧
        ∀ m (_ : 0 < m) (hm' : m + 1 < γ'.length), (γ'[m]'(by omega)) ∉ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro γ hlen hwalk hinter
    by_cases hpath : ∀ h k (hh : h < k) (hk : k < γ.length),
        γ[h]'(by omega) = γ[k]'hk → h = 0 ∧ k + 1 = γ.length
    · exact ⟨γ, ⟨hwalk, hpath⟩, rfl, rfl, hinter⟩
    · push Not at hpath
      obtain ⟨a, b, hab, hb, heq, _⟩ := hpath
      let γ₁ := γ.take a ++ γ.drop b
      have hlen1 : γ₁.length = a + (γ.length - b) := by
        simp [γ₁, List.length_append, List.length_take, List.length_drop,
          Nat.min_eq_left (by omega : a ≤ γ.length)]
      have hlt : γ₁.length < n := by rw [hlen1, ← hlen]; omega
      have hwalk1 : IsWalk D γ₁ :=
        ⟨by rw [hlen1]; omega, isChain_splice hwalk.2 hab hb heq⟩
      have hhead1 : γ₁.head? = γ.head? := by
        rw [head?_splice hab.le hb]
        split_ifs with ha0
        · subst ha0
          rw [← heq]
          cases γ with
          | nil => simp at hb
          | cons x xs => rfl
        · rfl
      have hlast1 : γ₁.getLast? = γ.getLast? := getLast?_splice hb
      have hinter1 : ∀ m (_ : 0 < m) (hm' : m + 1 < γ₁.length), (γ₁[m]'(by omega)) ∉ S := by
        intro m hm hm'
        by_cases hma : m < a
        · have hidx : γ₁[m]'(by omega) = γ[m]'(by omega) := by
            simp only [γ₁]
            rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
          rw [hidx]
          exact hinter m hm (by omega)
        · have hlen_take : (γ.take a).length = a := by simp [List.length_take]; omega
          have hge : (γ.take a).length ≤ m := by rw [hlen_take]; exact not_lt.mp hma
          have hidx : γ₁[m]'(by omega) = γ[b + (m - a)]'(by rw [hlen1] at hm'; omega) := by
            dsimp only [γ₁]
            rw [List.getElem_append_right hge, List.getElem_drop]
            congr 1; omega
          rw [hidx]
          refine hinter (b + (m - a)) (by omega) ?_
          rw [hlen1] at hm'
          omega
      obtain ⟨γ', hgp, hgh, hgl, hgi⟩ := ih γ₁.length hlt γ₁ rfl hwalk1 hinter1
      exact ⟨γ', hgp, hgh.trans hhead1, hgl.trans hlast1, hgi⟩

theorem exists_isWalk_iff_reflTransGen (D : Digraph V) (i j : V) :
    (∃ γ : List V, IsWalk D γ ∧ γ.head? = some i ∧ γ.getLast? = some j) ↔
      ReflTransGen D.Adj i j := by
  constructor
  · rintro ⟨γ, hwalk, hhd, hgl⟩
    have h : ∀ (l : List V) (a b : V),
        l.IsChain D.Adj → l.head? = some a → l.getLast? = some b → ReflTransGen D.Adj a b := by
      intro l
      induction l with
      | nil => intro _ _ _ h1 _; simp at h1
      | cons x xs ih =>
        intro a b hc h1 h2
        simp only [List.head?_cons, Option.some.injEq] at h1
        subst h1
        cases xs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at h2
          subst h2; exact .refl
        | cons y ys =>
          simp only [List.isChain_cons_cons] at hc
          exact .head hc.1 (ih y b hc.2 rfl (by simpa using h2))
    exact h γ i j hwalk.2 hhd hgl
  · intro h
    induction h with
    | refl => exact ⟨[i], ⟨by simp, by simp⟩, rfl, rfl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨γ, ⟨hlen, hc⟩, hhd, hgl⟩ := ih
      refine ⟨γ ++ [z], ⟨by simp [List.length_append], ?_⟩, ?_, ?_⟩
      · refine hc.append (by simp) fun a ha b hb ↦ ?_
        have ha' : a = y := Option.some.inj (ha.symm.trans hgl)
        have hb' : b = z := Option.some.inj (hb.symm.trans (by simp))
        rw [ha', hb']; exact hyz
      · rw [List.head?_append_of_ne_nil]
        · exact hhd
        · intro hnil; simp [hnil] at hlen
      · simp

theorem restrictedDigraph_adj_iff_isWalk (D : Digraph V) (S : Set V) (i j : S) :
    (restrictedDigraph D S).Adj i j ↔ i ≠ j ∧ ∃ γ : List V, IsWalk D γ ∧
      γ.head? = some i.1 ∧ γ.getLast? = some j.1 ∧
      ∀ m (_ : 0 < m) (hm' : m + 1 < γ.length), (γ[m]'(by omega)) ∉ S := by
  rw [restrictedDigraph_adj]
  refine and_congr_right fun _ ↦ ⟨fun ⟨γ, hp, h⟩ ↦ ⟨γ, hp.1, h⟩, fun ⟨γ, hw, hd, hl, hi⟩ ↦ ?_⟩
  obtain ⟨γ', hp', hd', hl', hi'⟩ := exists_isPath_of_isWalk (S := S) γ.length γ rfl hw hi
  exact ⟨γ', hp', hd'.trans hd, hl'.trans hl, hi'⟩

theorem restrictedDigraph_adj_of_adj {D : Digraph V} {S : Set V} {i j : S}
    (hne : i ≠ j) (hadj : D.Adj i.1 j.1) : (restrictedDigraph D S).Adj i j := by
  rw [restrictedDigraph_adj_iff_isWalk]
  refine ⟨hne, [i.1, j.1], ⟨by simp, List.isChain_cons_cons.mpr ⟨hadj, by simp⟩⟩, rfl, rfl,
    fun m hm hm' ↦ ?_⟩
  simp only [List.length_cons, List.length_nil] at hm'
  omega

theorem restrictedDigraph_isLoopless (D : Digraph V) (S : Set V) :
    (restrictedDigraph D S).IsLoopless := fun _ h ↦ h.1 rfl

theorem restrictedDigraph_isSymmetric {D : Digraph V} (hsym : D.IsSymmetric) (S : Set V) :
    (restrictedDigraph D S).IsSymmetric := by
  intro i j hij
  rw [restrictedDigraph_adj_iff_isWalk] at hij ⊢
  rcases hij with ⟨hne, γ, hw, hhd, hgl, hi⟩
  refine ⟨hne.symm, γ.reverse, ⟨by simpa using hw.1, ?_⟩, ?_, ?_, fun m hm hm' ↦ ?_⟩
  · rw [List.isChain_reverse]
    exact hw.2.imp fun _ _ h ↦ hsym h
  · simpa [List.head?_reverse] using hgl
  · simpa [List.getLast?_reverse] using hhd
  · rw [List.length_reverse] at hm'
    simp only [List.getElem_reverse]
    exact hi (γ.length - 1 - m) (by omega) (by omega)

private lemma restricted_reachable_of_isWalk {D : Digraph V} {S : Set V} :
    ∀ (n : ℕ) (γ : List V), γ.length = n → IsWalk D γ → ∀ (i j : S),
      γ.head? = some i.1 → γ.getLast? = some j.1 →
      ReflTransGen (restrictedDigraph D S).Adj i j := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro γ hlen hw i j hhd hgl
    by_cases hij : i = j
    · subst hij; exact .refl
    · by_cases hinter : ∀ m (_ : 0 < m) (hm' : m + 1 < γ.length), (γ[m]'(by omega)) ∉ S
      · exact .single
          ((restrictedDigraph_adj_iff_isWalk D S i j).mpr ⟨hij, γ, hw, hhd, hgl, hinter⟩)
      · push Not at hinter
        obtain ⟨m, hm, hm', hmS⟩ := hinter
        let k : S := ⟨γ[m]'(by omega), hmS⟩
        have htake_len : (γ.take (m + 1)).length < n := by
          simp only [List.length_take]; omega
        have hdrop_len : (γ.drop m).length < n := by
          simp only [List.length_drop]; omega
        have htake_walk : IsWalk D (γ.take (m + 1)) :=
          ⟨by simp only [List.length_take]; omega, isChain_take hw.2 (m + 1)⟩
        have hdrop_walk : IsWalk D (γ.drop m) :=
          ⟨by simp only [List.length_drop]; omega, isChain_drop hw.2 m⟩
        have htake_hd : (γ.take (m + 1)).head? = some i.1 := by
          cases γ with
          | nil => simp at hm'
          | cons x xs => simpa using hhd
        have htake_gl : (γ.take (m + 1)).getLast? = some k.1 :=
          getLast?_take_of_pos_le (Nat.succ_pos m) (by omega)
        have hdrop_hd : (γ.drop m).head? = some k.1 := by
          rw [List.head?_drop, List.getElem?_eq_getElem (by omega)]
        have hdrop_gl : (γ.drop m).getLast? = some j.1 := by
          rw [List.getLast?_drop, ite_eq_right (by omega)]
          exact hgl
        exact (ih _ htake_len _ rfl htake_walk i k htake_hd htake_gl).trans
          (ih _ hdrop_len _ rfl hdrop_walk k j hdrop_hd hdrop_gl)

theorem restrictedDigraph_isStronglyConnected {D : Digraph V} (hc : D.IsStronglyConnected)
    (S : Set V) : (restrictedDigraph D S).IsStronglyConnected := by
  intro i j
  obtain ⟨γ, hw, hhd, hgl⟩ := (exists_isWalk_iff_reflTransGen D i.1 j.1).mpr (hc i.1 j.1)
  exact restricted_reachable_of_isWalk γ.length γ rfl hw i j hhd hgl

theorem not_isDirectedRing_of_isLoopless_of_isSymmetric_of_three_le_card [Fintype V]
    {D : Digraph V} (hloop : D.IsLoopless) (hsym : D.IsSymmetric) (hcard : 3 ≤ Fintype.card V) :
    ¬ IsDirectedRing D := by
  classical
  rintro ⟨hreg, hconn⟩
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u⟩ := hne
  have hout : D.outDegree u = 1 := (hreg u).2
  obtain ⟨v, huv⟩ := Digraph.outDegree_pos_iff.mp (by rw [hout]; exact Nat.one_pos)
  have huv_ne : u ≠ v := hloop.ne_of_adj huv
  have hvu : D.Adj v u := hsym huv
  have hvout : D.outDegree v = 1 := (hreg v).2
  have hu_only : ∀ w, D.Adj u w → w = v := fun w huw ↦ by
    have hcard_le : ({v, w} : Finset V).card ≤ D.outDegree u := by
      rw [Digraph.outDegree_eq_card_filter]
      refine Finset.card_le_card fun z hz ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [huv, huw]
    by_contra hne_wv
    rw [Finset.card_pair (Ne.symm hne_wv), hout] at hcard_le
    omega
  have hv_only : ∀ w, D.Adj v w → w = u := fun w hvw ↦ by
    have hcard_le : ({u, w} : Finset V).card ≤ D.outDegree v := by
      rw [Digraph.outDegree_eq_card_filter]
      refine Finset.card_le_card fun z hz ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [hvu, hvw]
    by_contra hne_wu
    rw [Finset.card_pair (Ne.symm hne_wu), hvout] at hcard_le
    omega
  have hnotuniv : ({u, v} : Set V) ≠ Set.univ := fun heq ↦ by
    have hcard' : Fintype.card V = 2 := by
      have h1 : (Finset.univ : Finset V) = {u, v} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hx : x ∈ ({u, v} : Set V) := heq.symm ▸ Set.mem_univ x
        simpa using hx
      rw [← Finset.card_univ, h1, Finset.card_pair huv_ne]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ :=
    hconn.exists_adj_mem_notMem (S := ({u, v} : Set V)) (⟨u, Set.mem_insert u {v}⟩) hnotuniv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha hb
  rcases ha with rfl | rfl
  · exact hb.2 (hu_only b hab)
  · exact hb.1 (hv_only b hab)

/-! #### Matrix aperiodicity vs cycle-length GCD aperiodicity -/

private lemma exists_pow_pos_of_isWalk {P : Matrix V V ℝ} [Fintype V] [DecidableEq V]
    (hnn : ∀ i j, 0 ≤ P i j) {γ : List V} (hw : IsWalk P.supportDigraph γ)
    {i j : V} (hd : γ.head? = some i) (hl : γ.getLast? = some j) (h2 : 2 ≤ γ.length) :
    0 < (P ^ (γ.length - 1)) i j := by
  have h : ∀ (l : List V) (a b : V), 2 ≤ l.length → l.IsChain P.supportDigraph.Adj →
      l.head? = some a → l.getLast? = some b → 0 < (P ^ (l.length - 1)) a b := by
    intro l
    induction l with
    | nil => intro _ _ h2 _; simp at h2
    | cons x xs ih =>
      intro a b h2 hc hhd hgl
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      cases xs with
      | nil => simp at h2
      | cons y ys =>
        simp only [List.isChain_cons_cons] at hc
        cases ys with
        | nil =>
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hgl
          subst hgl
          simpa using hc.1
        | cons z zs =>
          have hsub : 0 < (P ^ ((y :: z :: zs).length - 1)) y b :=
            ih y b (by simp) hc.2 rfl (by simpa using hgl)
          have hstep : 0 < P x y := hc.1
          have hlen : ((x :: y :: z :: zs).length - 1) = 1 + ((y :: z :: zs).length - 1) := by
            simp; omega
          rw [hlen, pow_add, Matrix.mul_apply]
          refine Finset.sum_pos' (fun m _ ↦ mul_nonneg (by simpa using hnn x m)
            (Matrix.pow_apply_nonneg hnn _ m b)) ⟨y, Finset.mem_univ y, ?_⟩
          simpa using mul_pos hstep hsub
  exact h γ i j h2 hw.2 hd hl

private lemma exists_isWalk_of_pow_pos {P : Matrix V V ℝ} [Fintype V] [DecidableEq V]
    (hnn : ∀ i j, 0 ≤ P i j) :
    ∀ (k : ℕ) (i j : V), 0 < (P ^ k) i j →
      ∃ γ : List V, IsWalk P.supportDigraph γ ∧ γ.head? = some i ∧ γ.getLast? = some j ∧
        γ.length = k + 1 := by
  intro k
  induction k with
  | zero =>
    intro i j hpos
    by_cases hij : i = j
    · subst hij; exact ⟨[i], ⟨by simp, by simp⟩, rfl, rfl, rfl⟩
    · simp [hij] at hpos
  | succ k ih =>
    intro i j hpos
    rw [pow_succ, Matrix.mul_apply] at hpos
    obtain ⟨m, _, hm⟩ := (Finset.sum_pos_iff_of_nonneg fun l _ ↦
      mul_nonneg (Matrix.pow_apply_nonneg hnn k i l) (hnn l j)).mp hpos
    have h1 : 0 < (P ^ k) i m := lt_of_le_of_ne (Matrix.pow_apply_nonneg hnn k i m) fun h0 ↦ by
      simp [← h0] at hm
    have h2 : 0 < P m j := lt_of_le_of_ne (hnn m j) fun h0 ↦ by simp [← h0] at hm
    obtain ⟨γ, hw, hd, hl, hlen⟩ := ih i m h1
    refine ⟨γ ++ [j], ⟨by simp [List.length_append], ?_⟩, ?_, ?_, by simp [hlen]⟩
    · refine hw.2.append (by simp) fun a ha b hb ↦ ?_
      have ha' : a = m := Option.some.inj (ha.symm.trans hl)
      have hb' : b = j := Option.some.inj (hb.symm.trans (by simp))
      rw [ha', hb']; exact h2
    · rw [List.head?_append_of_ne_nil]
      · exact hd
      · intro hnil; simp [hnil] at hlen
    · simp

private lemma dvd_length_of_closed_isWalk (D : Digraph V) (d : ℕ)
    (hd : ∀ γ : List V, IsCycle D γ → d ∣ γ.length - 1) :
    ∀ (n : ℕ) (γ : List V), γ.length = n → IsWalk D γ → 2 ≤ γ.length →
      γ.head? = γ.getLast? → d ∣ γ.length - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro γ hlen hw h2 hclosed
    by_cases hpath : ∀ h k (hh : h < k) (hk : k < γ.length),
        γ[h]'(by omega) = γ[k]'hk → h = 0 ∧ k + 1 = γ.length
    · exact hd γ ⟨⟨hw, hpath⟩, h2, hclosed⟩
    · push Not at hpath
      obtain ⟨a, b, hab, hb, heq, hbad⟩ := hpath
      let γ_in := (γ.drop a).take (b - a + 1)
      let γ_out := γ.take a ++ γ.drop b
      have hin_len : γ_in.length = b - a + 1 := by
        simp [γ_in, List.length_take, List.length_drop]; omega
      have hout_len : γ_out.length = a + (γ.length - b) := by
        simp [γ_out, List.length_append, List.length_take, List.length_drop,
          Nat.min_eq_left (by omega : a ≤ γ.length)]
      have hin_lt : γ_in.length < n := by
        rw [hin_len, ← hlen]; omega
      have hout_lt : γ_out.length < n := by
        rw [hout_len, ← hlen]; omega
      have hin_walk : IsWalk D γ_in :=
        ⟨by rw [hin_len]; omega, isChain_take (isChain_drop hw.2 a) (b - a + 1)⟩
      have hin_hd : γ_in.head? = some (γ[a]'(by omega)) := by
        rw [List.head?_take, ite_eq_right (by omega), List.head?_drop,
          List.getElem?_eq_getElem (by omega)]
      have hin_gl : γ_in.getLast? = some (γ[b]'hb) := by
        have hg := getLast?_take_of_pos_le (l := γ.drop a) (a := b - a + 1) (by omega)
          (by simp [List.length_drop]; omega)
        simp only [γ_in, hg, Nat.add_sub_cancel, List.getElem_drop]
        congr 2; omega
      have hin_closed : γ_in.head? = γ_in.getLast? := by
        rw [hin_hd, hin_gl, heq]
      have hd_in : d ∣ γ_in.length - 1 :=
        ih γ_in.length hin_lt γ_in rfl hin_walk (by rw [hin_len]; omega) hin_closed
      have hout_walk : IsWalk D γ_out :=
        ⟨by rw [hout_len]; omega, isChain_splice hw.2 hab hb heq⟩
      have hout_hd : γ_out.head? = γ.head? := by
        rw [head?_splice hab.le hb]
        split_ifs with ha0
        · subst ha0
          rw [← heq]
          cases γ with
          | nil => simp at h2
          | cons x xs => rfl
        · rfl
      have hout_gl : γ_out.getLast? = γ.getLast? := getLast?_splice hb
      have hout_closed : γ_out.head? = γ_out.getLast? := hout_hd.trans (hclosed.trans hout_gl.symm)
      have hd_out : d ∣ γ_out.length - 1 := by
        by_cases h2out : 2 ≤ γ_out.length
        · exact ih γ_out.length hout_lt γ_out rfl hout_walk h2out hout_closed
        · have h1 : γ_out.length = 1 := by
            have := hout_walk.1; omega
          rw [h1]; simp
      have hsum : γ.length - 1 = (γ_in.length - 1) + (γ_out.length - 1) := by
        rw [hin_len, hout_len]; omega
      rw [hsum]
      exact dvd_add hd_in hd_out

/-- For an irreducible nonnegative matrix `P` on a nonempty finite set, matrix aperiodicity in the
sense of `Matrix.IsAperiodic` is equivalent to cycle-length GCD aperiodicity of `P.supportDigraph`.
-/
theorem isAperiodic_iff_isAperiodicDigraph [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hIrr : P.IsIrreducible) :
    P.IsAperiodic ↔ IsAperiodicDigraph P.supportDigraph := by
  rw [Matrix.isAperiodic_iff_matrixPeriod_eq_one hIrr, isAperiodicDigraph_def]
  set S := {l : ℕ | ∃ γ : List V, IsCycle P.supportDigraph γ ∧ γ.length = l + 1}
  constructor
  · intro hper
    refine Nat.dvd_one.mp ?_
    obtain ⟨i₀⟩ := ‹Nonempty V›
    rw [← hper, Matrix.matrixPeriod_eq_statePeriod hIrr i₀, Matrix.dvd_statePeriod_iff]
    intro k hk1 hkpos
    obtain ⟨γ, hw, hd, hl, hlen⟩ := exists_isWalk_of_pow_pos hIrr.nonneg k i₀ i₀ hkpos
    have h2 : 2 ≤ γ.length := by omega
    have hdiv := dvd_length_of_closed_isWalk P.supportDigraph (Nat.setGcd S)
      (fun γ' hc ↦ Nat.setGcd_dvd_of_mem ⟨γ', hc, by have := hc.2.1; omega⟩)
      γ.length γ rfl hw h2 (hd.trans hl.symm)
    have hkeq : k = γ.length - 1 := by omega
    rwa [hkeq]
  · intro hgcd
    have hdvd : Matrix.matrixPeriod P ∣ Nat.setGcd S := by
      rw [Nat.dvd_setGcd_iff]
      rintro l ⟨γ, hc, hlen⟩
      cases hγ : γ with
      | nil => simp [hγ] at hlen
      | cons i rest =>
        have hd : γ.head? = some i := by simp [hγ]
        have hl : γ.getLast? = some i := hc.2.2.symm.trans hd
        have hpos : 0 < (P ^ (γ.length - 1)) i i :=
          exists_pow_pos_of_isWalk hIrr.nonneg hc.1.1 hd hl hc.2.1
        rw [Matrix.matrixPeriod_eq_statePeriod hIrr i]
        have h2 : 2 ≤ γ.length := hc.2.1
        have hlen1 : γ.length - 1 = l := by omega
        have hdvd_i := Matrix.statePeriod_dvd_of_pow_pos (k := γ.length - 1) (by omega) hpos
        rwa [hlen1] at hdvd_i
    rw [hgcd] at hdvd
    exact Nat.dvd_one.mp hdvd

end Papers.arxiv_2506_18195
