module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Đorđe Mitrović, Gabriel Verret, "On
   transitive permutation groups with exponential graph growth", arXiv:2508.12588,
   https://arxiv.org/abs/2508.12588. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HomologicalCover.Basic
public import PaperLib.Combinatorics.SimpleGraph.HomologicalCover.Lifting
public import PaperLib.Combinatorics.SimpleGraph.LocalAction.Defs

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FinCases

/-!
# Families of Homological Covers of Complete Bipartite Graphs

Formalization of Section 2 (`\label{SectionCoversOfKnn}`, Lemma 2.1 `\label{Gamma}`) of
Đorđe Mitrović and Gabriel Verret, *On transitive permutation groups with exponential graph
growth*, `arXiv:2508.12588` (2025): given $n \ge 2$ and a transitive permutation group
$L \le \mathrm{Perm}(\mathrm{Fin}\, n)$, we construct arbitrarily large connected $n$-regular
bipartite locally-$L$ graph-group pairs $(\Gamma, G)$ equipped with a $G$-invariant $2n$-part
partition $\{X_i, Y_i\}_{i \in \mathrm{Fin}\, n}$, a bipartition-swapping involution $f \in G$, and
bipartition-preserving kernel $S$ acting on the partition parts permutation-isomorphically to
$L \times L$, obtained as homological $p$-covers of $K_{n,n}$ for large odd primes $p$.

## Main declarations

* `Papers.arxiv_2508_12588.BipartiteCoverData`: bundled data of a finite graph-group pair
  $(\Gamma, G)$ satisfying conditions (1)–(5) of Lemma 2.1 (`\label{Gamma}`).
* `Papers.arxiv_2508_12588.baseBipartiteCoverData`: construction of the base pair on
  $K_{n,n}$ with $G_0 = (L \times L) \rtimes \langle f_0 \rangle$.
* `Papers.arxiv_2508_12588.liftBipartiteCoverData`: lifting of `BipartiteCoverData` along the
  homological $(\mathbb{Z}/m\mathbb{Z})$-cover for any odd modulus $m$.
* `Papers.arxiv_2508_12588.exists_bipartiteCoverData_large`: Lemma 2.1 (`\label{Gamma}`),
  producing `BipartiteCoverData L M` with $|V(\Gamma)| \ge M$ for every $M \in \mathbb{N}$.

## Source correspondence

* `\label{Gamma}` (`BlockComplement.tex`, lines 228–256):
  `BipartiteCoverData`, `baseBipartiteCoverData`, `liftBipartiteCoverData`,
  `exists_bipartiteCoverData_large`.
-/

@[expose] public section

namespace Papers.arxiv_2508_12588

open SimpleGraph

/-- Bundled graph-group pair $(\Gamma, G)$ satisfying all conclusions (1)–(5) of Lemma 2.1
(`\label{Gamma}`) for a transitive permutation group $L \le \mathrm{Perm}(\mathrm{Fin}\, n)$:
1. $\Gamma$ is finite, connected, $n$-regular, and bipartite with parts $X$ and $Y$;
2. $(\Gamma, G)$ is locally-$L$;
3. $V$ admits a $G$-invariant partition into $2n$ sets $X_i, Y_i$ ($i : \mathrm{Fin}\, n$) with
   $\bigcup_i X_i = X$, $\bigcup_i Y_i = Y$, and every $v \in X$ has a unique neighbor in each
   $Y_i$;
4. an involution $f \in G$ swaps $X_i$ and $Y_i$ for every $i : \mathrm{Fin}\, n$;
5. the bipartition-preserving subgroup $S = \{g \in G : g \cdot X = X \land g \cdot Y = Y\}$
   satisfies $S \sqcup \langle f \rangle = G$, $f S f^{-1} = S$, projects surjectively onto
   $L \times L$ intertwining the induced action on $(X_0, \dots, X_{n-1}, Y_0, \dots, Y_{n-1})$,
   and realizes every $(1, \pi) \in L \times L$ inside $G_v$ for every $v \in X$. -/
structure BipartiteCoverData {n : ℕ} (L : Subgroup (Equiv.Perm (Fin n))) where
  /-- Vertex type of $\Gamma$. -/
  V : Type
  /-- Finiteness of $V$. -/
  [fintypeV : Fintype V]
  /-- Decidable equality on $V$. -/
  [decEqV : DecidableEq V]
  /-- Underlying simple graph $\Gamma$. -/
  Γ : SimpleGraph V
  /-- Decidable adjacency on $\Gamma$. -/
  [decAdj : DecidableRel Γ.Adj]
  /-- Vertex-transitive automorphism subgroup $G \le \mathrm{Aut}(\Gamma)$. -/
  G : Subgroup (Γ ≃g Γ)
  /-- First bipartition set $X \subseteq V$. -/
  X : Set V
  /-- Second bipartition set $Y \subseteq V$. -/
  Y : Set V
  /-- Parts $X_0, \dots, X_{n-1}$ partitioning $X$. -/
  Xpart : Fin n → Set V
  /-- Parts $Y_0, \dots, Y_{n-1}$ partitioning $Y$. -/
  Ypart : Fin n → Set V
  /-- Bipartition-swapping involution $f \in G$. -/
  f : G
  /-- Kernel $S \le G$ of the action of $G$ on $\{X, Y\}$. -/
  S : Subgroup G
  /-- Surjective homomorphism $S \twoheadrightarrow L \times L$ giving the action on
  $\mathcal{P}$. -/
  toProd : S →* L × L
  /-- Condition (1a): $\Gamma$ is connected. -/
  connected : Γ.Connected
  /-- Condition (1b): $\Gamma$ is $n$-regular. -/
  regular : Γ.IsRegularOfDegree n
  /-- Condition (1c): $\Gamma$ is bipartite with parts $X, Y$. -/
  bipartiteWith : Γ.IsBipartiteWith X Y
  /-- Condition (1d): $X \cup Y = \mathrm{univ}$. -/
  union_XY : X ∪ Y = Set.univ
  /-- Condition (2): $(\Gamma, G)$ is locally-$L$. -/
  locallyPerm : Γ.IsLocallyPerm G L
  /-- Condition (3a): $\bigcup_{i} X_i = X$. -/
  iUnion_Xpart : (⋃ i, Xpart i) = X
  /-- Condition (3b): $\bigcup_{i} Y_i = Y$. -/
  iUnion_Ypart : (⋃ i, Ypart i) = Y
  /-- Condition (3c): pairwise disjointness of $X_i$. -/
  pairwiseDisjoint_Xpart : Pairwise fun i j ↦ Disjoint (Xpart i) (Xpart j)
  /-- Condition (3d): pairwise disjointness of $Y_i$. -/
  pairwiseDisjoint_Ypart : Pairwise fun i j ↦ Disjoint (Ypart i) (Ypart j)
  /-- Condition (3e): every $v \in X$ has a unique neighbor in each $Y_i$. -/
  existsUnique_adj_Ypart : ∀ v ∈ X, ∀ i : Fin n, ∃! y : V, y ∈ Ypart i ∧ Γ.Adj v y
  /-- Condition (4a): $f^2 = 1$. -/
  f_sq : f * f = 1
  /-- Condition (4b): $f \cdot X_i = Y_i$. -/
  f_image_Xpart : ∀ i : Fin n, f.1 '' Xpart i = Ypart i
  /-- Condition (4c): $f \cdot Y_i = X_i$. -/
  f_image_Ypart : ∀ i : Fin n, f.1 '' Ypart i = Xpart i
  /-- Characterization of $S$: $g \in S$ iff $g$ preserves $X$ and $Y$. -/
  mem_S_iff : ∀ g : G, g ∈ S ↔ g.1 '' X = X ∧ g.1 '' Y = Y
  /-- Condition (5a-i): $G = \langle S, f \rangle$. -/
  sup_S_zpowers_f : S ⊔ Subgroup.zpowers f = ⊤
  /-- Condition (5a-ii): $f$ normalizes $S$. -/
  f_conj_S : ∀ s ∈ S, f * s * f⁻¹ ∈ S
  /-- Condition (5b-i): `toProd` is surjective onto $L \times L$. -/
  toProd_surjective : Function.Surjective toProd
  /-- Condition (5b-ii): $s \in S$ permutes $X_i$ via `(toProd s).1`. -/
  s_image_Xpart : ∀ (s : S) (i : Fin n), s.1.1 '' Xpart i = Xpart ((toProd s).1.1 i)
  /-- Condition (5b-iii): $s \in S$ permutes $Y_i$ via `(toProd s).2`. -/
  s_image_Ypart : ∀ (s : S) (i : Fin n), s.1.1 '' Ypart i = Ypart ((toProd s).2.1 i)
  /-- Condition (5c): for every $v \in X$ and $\pi \in L$, there exists $s \in S$ fixing $v$
  with `toProd s = (1, π)`. -/
  exists_stabilizer_toProd : ∀ v ∈ X, ∀ π : L, ∃ s : S, s.1.1 v = v ∧ toProd s = (1, π)

attribute [local instance] BipartiteCoverData.fintypeV BipartiteCoverData.decEqV
  BipartiteCoverData.decAdj

section BasePair

variable {n : ℕ} (L : Subgroup (Equiv.Perm (Fin n)))

/-- Graph automorphism of $K_{n,n} = \mathrm{completeBipartiteGraph}\, (\mathrm{Fin}\, n)\,
(\mathrm{Fin}\, n)$ induced by $(\pi_1, \pi_2) \in \mathrm{Perm}(\mathrm{Fin}\, n)^2$. -/
def baseDiagIso (π : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    completeBipartiteGraph (Fin n) (Fin n) ≃g completeBipartiteGraph (Fin n) (Fin n) where
  toEquiv := Equiv.sumCongr π.1 π.2
  map_rel_iff' {u v} := by
    cases u <;> cases v <;> simp [completeBipartiteGraph]

lemma baseDiagIso_mul (π₁ π₂ : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    baseDiagIso (π₁ * π₂) = baseDiagIso π₁ * baseDiagIso π₂ := by
  ext x
  cases x <;> rfl

lemma baseDiagIso_one :
    baseDiagIso (1 : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) = 1 := by
  ext x
  cases x <;> rfl

/-- Bipartition-swapping involution $f_0$ on $K_{n,n}$ exchanging `inl i` and `inr i`. -/
def baseFlipIso (n : ℕ) :
    completeBipartiteGraph (Fin n) (Fin n) ≃g completeBipartiteGraph (Fin n) (Fin n) where
  toEquiv := Equiv.sumComm (Fin n) (Fin n)
  map_rel_iff' {u v} := by
    cases u <;> cases v <;> simp [completeBipartiteGraph]

lemma baseFlipIso_mul_self (n : ℕ) :
    baseFlipIso n * baseFlipIso n = 1 := by
  ext x
  cases x <;> rfl

lemma baseFlipIso_conj_baseDiagIso (π : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    baseFlipIso n * baseDiagIso π * (baseFlipIso n)⁻¹ = baseDiagIso (π.2, π.1) := by
  ext x
  cases x <;> rfl

/-- Subgroup $S_0 \cong L \times L$ of diagonal automorphisms of $K_{n,n}$. -/
def baseSubgroupS :
    Subgroup
      (completeBipartiteGraph (Fin n) (Fin n) ≃g completeBipartiteGraph (Fin n) (Fin n)) where
  carrier := { φ | ∃ π : L × L, baseDiagIso (π.1.1, π.2.1) = φ }
  mul_mem' := by
    rintro _ _ ⟨π₁, rfl⟩ ⟨π₂, rfl⟩
    exact ⟨π₁ * π₂, baseDiagIso_mul (π₁.1.1, π₁.2.1) (π₂.1.1, π₂.2.1)⟩
  one_mem' := ⟨1, baseDiagIso_one⟩
  inv_mem' := by
    rintro _ ⟨π, rfl⟩
    refine ⟨π⁻¹, ?_⟩
    apply mul_left_cancel (a := baseDiagIso (π.1.1, π.2.1))
    rw [← baseDiagIso_mul (π.1.1, π.2.1) (π⁻¹.1.1, π⁻¹.2.1)]
    have hprod : (π.1.1, π.2.1) * (π⁻¹.1.1, π⁻¹.2.1) = 1 := by
      ext i <;> simp
    rw [hprod, baseDiagIso_one, mul_inv_cancel]

/-- Subgroup $G_0 = S_0 \sqcup \langle f_0 \rangle \le \mathrm{Aut}(K_{n,n})$. -/
def baseSubgroupG :
    Subgroup (completeBipartiteGraph (Fin n) (Fin n) ≃g completeBipartiteGraph (Fin n) (Fin n)) :=
  baseSubgroupS L ⊔ Subgroup.zpowers (baseFlipIso n)

lemma mem_baseSubgroupG_iff (φ : completeBipartiteGraph (Fin n) (Fin n) ≃g
    completeBipartiteGraph (Fin n) (Fin n)) :
    φ ∈ baseSubgroupG L ↔ φ ∈ baseSubgroupS L ∨ φ * (baseFlipIso n)⁻¹ ∈ baseSubgroupS L := by
  let K : Subgroup (completeBipartiteGraph (Fin n) (Fin n) ≃g
      completeBipartiteGraph (Fin n) (Fin n)) :=
    { carrier := { ψ | ψ ∈ baseSubgroupS L ∨ ψ * (baseFlipIso n)⁻¹ ∈ baseSubgroupS L }
      one_mem' := Or.inl (baseSubgroupS L).one_mem
      mul_mem' := by
        have hf_sq : baseFlipIso n * baseFlipIso n = 1 := baseFlipIso_mul_self n
        have hf_inv : (baseFlipIso n)⁻¹ = baseFlipIso n :=
          inv_eq_of_mul_eq_one_right hf_sq
        have hconj : ∀ s ∈ baseSubgroupS L,
            baseFlipIso n * s * baseFlipIso n ∈ baseSubgroupS L := by
          rintro _ ⟨π, rfl⟩
          have h1 : baseFlipIso n * baseDiagIso (π.1.1, π.2.1) * baseFlipIso n =
              baseFlipIso n * baseDiagIso (π.1.1, π.2.1) * (baseFlipIso n)⁻¹ := by rw [hf_inv]
          rw [h1, baseFlipIso_conj_baseDiagIso]
          exact ⟨(π.2, π.1), rfl⟩
        rintro a b (ha | ha) (hb | hb)
        · exact Or.inl ((baseSubgroupS L).mul_mem ha hb)
        · right
          have h1 : a * (b * (baseFlipIso n)⁻¹) ∈ baseSubgroupS L :=
            (baseSubgroupS L).mul_mem ha hb
          simpa [mul_assoc] using h1
        · right
          have h1 : (a * (baseFlipIso n)⁻¹) * (baseFlipIso n * b * baseFlipIso n) ∈
              baseSubgroupS L :=
            (baseSubgroupS L).mul_mem ha (hconj b hb)
          have h2 : (a * (baseFlipIso n)⁻¹) * (baseFlipIso n * b * baseFlipIso n) =
              a * b * (baseFlipIso n)⁻¹ := by
            rw [hf_inv]
            calc
              a * baseFlipIso n * (baseFlipIso n * b * baseFlipIso n)
                = a * (baseFlipIso n * baseFlipIso n) * b * baseFlipIso n := by simp [mul_assoc]
              _ = a * b * baseFlipIso n := by rw [hf_sq, mul_one]
          rwa [h2] at h1
        · left
          have h1 : (a * (baseFlipIso n)⁻¹) *
              (baseFlipIso n * (b * (baseFlipIso n)⁻¹) * baseFlipIso n) ∈ baseSubgroupS L :=
            (baseSubgroupS L).mul_mem ha (hconj _ hb)
          have h2 : (a * (baseFlipIso n)⁻¹) *
              (baseFlipIso n * (b * (baseFlipIso n)⁻¹) * baseFlipIso n) = a * b := by
            rw [hf_inv]
            calc
              a * baseFlipIso n * (baseFlipIso n * (b * baseFlipIso n) * baseFlipIso n)
                = a * (baseFlipIso n * baseFlipIso n) * b * (baseFlipIso n * baseFlipIso n) := by
                  simp [mul_assoc]
              _ = a * b := by rw [hf_sq, mul_one, mul_one]
          rwa [h2] at h1
      inv_mem' := by
        have hf_sq : baseFlipIso n * baseFlipIso n = 1 := baseFlipIso_mul_self n
        have hf_inv : (baseFlipIso n)⁻¹ = baseFlipIso n :=
          inv_eq_of_mul_eq_one_right hf_sq
        have hconj : ∀ s ∈ baseSubgroupS L,
            baseFlipIso n * s * baseFlipIso n ∈ baseSubgroupS L := by
          rintro _ ⟨π, rfl⟩
          have h1 : baseFlipIso n * baseDiagIso (π.1.1, π.2.1) * baseFlipIso n =
              baseFlipIso n * baseDiagIso (π.1.1, π.2.1) * (baseFlipIso n)⁻¹ := by rw [hf_inv]
          rw [h1, baseFlipIso_conj_baseDiagIso]
          exact ⟨(π.2, π.1), rfl⟩
        rintro a (ha | ha)
        · exact Or.inl ((baseSubgroupS L).inv_mem ha)
        · right
          have h1 : baseFlipIso n * (a * (baseFlipIso n)⁻¹)⁻¹ * baseFlipIso n ∈ baseSubgroupS L :=
            hconj _ ((baseSubgroupS L).inv_mem ha)
          have h2 : baseFlipIso n * (a * (baseFlipIso n)⁻¹)⁻¹ * baseFlipIso n =
              a⁻¹ * (baseFlipIso n)⁻¹ := by
            rw [mul_inv_rev, inv_inv, hf_inv]
            calc
              baseFlipIso n * (baseFlipIso n * a⁻¹) * baseFlipIso n
                = (baseFlipIso n * baseFlipIso n) * a⁻¹ * baseFlipIso n := by simp [mul_assoc]
              _ = a⁻¹ * baseFlipIso n := by rw [hf_sq, one_mul]
          rwa [h2] at h1 }
  refine ⟨fun hφ ↦ ?_, fun hφ ↦ ?_⟩
  · have hle : baseSubgroupG L ≤ K := by
      refine sup_le (fun s hs ↦ Or.inl hs) (Subgroup.zpowers_le.mpr ?_)
      right
      rw [mul_inv_cancel]
      exact (baseSubgroupS L).one_mem
    exact hle hφ
  · rcases hφ with hS | hSf
    · exact Subgroup.mem_sup_left hS
    · have hf_mem : baseFlipIso n ∈ baseSubgroupG L :=
        Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
      have hSf_mem : φ * (baseFlipIso n)⁻¹ ∈ baseSubgroupG L := Subgroup.mem_sup_left hSf
      simpa [mul_assoc] using (baseSubgroupG L).mul_mem hSf_mem hf_mem

/-- Kernel subgroup $S_0 \le G_0$ of automorphisms preserving each side of $K_{n,n}$. -/
def baseSubgroupS0 : Subgroup (baseSubgroupG L) :=
  (baseSubgroupS L).comap (baseSubgroupG L).subtype

/-- Canonical isomorphism $S_0 \to L \times L$ on the diagonal subgroup of
$\mathrm{Aut}(K_{n,n})$. -/
def baseToProdHom : baseSubgroupS0 L →* L × L where
  toFun s :=
    (⟨Equiv.mk
        (fun i ↦ match s.1.1 (Sum.inl i) with | Sum.inl j => j | Sum.inr _ => i)
        (fun i ↦ match s.1.1.symm (Sum.inl i) with | Sum.inl j => j | Sum.inr _ => i)
        (fun i ↦ by
          obtain ⟨π, hπ⟩ := s.2
          dsimp only [Subgroup.coe_subtype] at hπ
          rw [← hπ]; simp [baseDiagIso])
        (fun i ↦ by
          obtain ⟨π, hπ⟩ := s.2
          dsimp only [Subgroup.coe_subtype] at hπ
          rw [← hπ]; simp [baseDiagIso]),
      by
        obtain ⟨π, hπ⟩ := s.2
        dsimp only [Subgroup.coe_subtype] at hπ
        have h1 : Equiv.mk
            (fun i ↦ match s.1.1 (Sum.inl i) with | Sum.inl j => j | Sum.inr _ => i)
            (fun i ↦ match s.1.1.symm (Sum.inl i) with | Sum.inl j => j | Sum.inr _ => i)
            (fun _ ↦ by rw [← hπ]; simp [baseDiagIso])
            (fun _ ↦ by rw [← hπ]; simp [baseDiagIso]) = π.1.1 := by
          apply Equiv.ext; intro i
          change (match s.1.1 (Sum.inl i) with | Sum.inl j => j | Sum.inr _ => i) = π.1.1 i
          rw [← hπ]; rfl
        exact h1 ▸ π.1.2⟩,
     ⟨Equiv.mk
        (fun i ↦ match s.1.1 (Sum.inr i) with | Sum.inl _ => i | Sum.inr j => j)
        (fun i ↦ match s.1.1.symm (Sum.inr i) with | Sum.inl _ => i | Sum.inr j => j)
        (fun i ↦ by
          obtain ⟨π, hπ⟩ := s.2
          dsimp only [Subgroup.coe_subtype] at hπ
          rw [← hπ]; simp [baseDiagIso])
        (fun i ↦ by
          obtain ⟨π, hπ⟩ := s.2
          dsimp only [Subgroup.coe_subtype] at hπ
          rw [← hπ]; simp [baseDiagIso]),
      by
        obtain ⟨π, hπ⟩ := s.2
        dsimp only [Subgroup.coe_subtype] at hπ
        have h2 : Equiv.mk
            (fun i ↦ match s.1.1 (Sum.inr i) with | Sum.inl _ => i | Sum.inr j => j)
            (fun i ↦ match s.1.1.symm (Sum.inr i) with | Sum.inl _ => i | Sum.inr j => j)
            (fun _ ↦ by rw [← hπ]; simp [baseDiagIso])
            (fun _ ↦ by rw [← hπ]; simp [baseDiagIso]) = π.2.1 := by
          apply Equiv.ext; intro i
          change (match s.1.1 (Sum.inr i) with | Sum.inl _ => i | Sum.inr j => j) = π.2.1 i
          rw [← hπ]; rfl
        exact h2 ▸ π.2.2⟩)
  map_one' := by ext i <;> rfl
  map_mul' s₁ s₂ := by
    obtain ⟨π₁, hπ₁⟩ := s₁.2
    obtain ⟨π₂, hπ₂⟩ := s₂.2
    dsimp only [Subgroup.coe_subtype] at hπ₁ hπ₂
    apply Prod.ext
    · apply Subtype.ext; apply Equiv.ext; intro i
      simp only [Subgroup.coe_mul, Function.comp_apply, Prod.fst_mul, Equiv.Perm.coe_mul]
      dsimp only [Equiv.coe_fn_mk]
      rw [RelIso.mul_apply, ← hπ₁, ← hπ₂]
      rfl
    · apply Subtype.ext; apply Equiv.ext; intro i
      simp only [Subgroup.coe_mul, Function.comp_apply, Prod.snd_mul, Equiv.Perm.coe_mul]
      dsimp only [Equiv.coe_fn_mk]
      rw [RelIso.mul_apply, ← hπ₁, ← hπ₂]
      rfl

/-- Base `BipartiteCoverData` on $K_{n,n}$ (`completeBipartiteGraph (Fin n) (Fin n)`) for $n \ge 2$
and a transitive permutation group $L \le \mathrm{Perm}(\mathrm{Fin}\, n)$. -/
def baseBipartiteCoverData (hn : 2 ≤ n) [MulAction.IsPretransitive L (Fin n)] :
    BipartiteCoverData L where
  V := Fin n ⊕ Fin n
  Γ := completeBipartiteGraph (Fin n) (Fin n)
  decAdj u v := (completeBipartiteGraph_adj (Fin n) (Fin n) u v).symm ▸ inferInstance
  G := baseSubgroupG L
  X := Set.range Sum.inl
  Y := Set.range Sum.inr
  Xpart i := {Sum.inl i}
  Ypart i := {Sum.inr i}
  f := ⟨baseFlipIso n, Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩
  S := baseSubgroupS0 L
  toProd := baseToProdHom L
  connected := by
    let x₀ : Fin n ⊕ Fin n := Sum.inl ⟨0, by omega⟩
    let y₀ : Fin n ⊕ Fin n := Sum.inr ⟨0, by omega⟩
    have hreach : ∀ v : Fin n ⊕ Fin n,
        (completeBipartiteGraph (Fin n) (Fin n)).Reachable x₀ v := by
      intro v
      cases v with
      | inl i =>
        have h1 : (completeBipartiteGraph (Fin n) (Fin n)).Adj x₀ y₀ := by
          simp [x₀, y₀, completeBipartiteGraph]
        have h2 : (completeBipartiteGraph (Fin n) (Fin n)).Adj y₀ (Sum.inl i) := by
          simp [y₀, completeBipartiteGraph]
        exact h1.reachable.trans h2.reachable
      | inr j =>
        have h1 : (completeBipartiteGraph (Fin n) (Fin n)).Adj x₀ (Sum.inr j) := by
          simp [x₀, completeBipartiteGraph]
        exact h1.reachable
    exact (connected_iff _).mpr ⟨fun u v ↦ (hreach u).symm.trans (hreach v), ⟨x₀⟩⟩
  regular v := by
    classical
    cases v with
    | inl i =>
      let he : (completeBipartiteGraph (Fin n) (Fin n)).neighborSet (Sum.inl i) ≃ Fin n :=
        { toFun := fun w ↦ match w.1 with | Sum.inl _ => i | Sum.inr j => j
          invFun := fun j ↦ ⟨Sum.inr j, by simp [completeBipartiteGraph]⟩
          left_inv := fun ⟨w, hw⟩ ↦ by
            cases w with
            | inl _ => simp [completeBipartiteGraph] at hw
            | inr j => rfl
          right_inv := fun _ ↦ rfl }
      simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_def, Set.toFinset_card]
      simpa using (Fintype.card_congr he).trans (Fintype.card_fin n)
    | inr i =>
      let he : (completeBipartiteGraph (Fin n) (Fin n)).neighborSet (Sum.inr i) ≃ Fin n :=
        { toFun := fun w ↦ match w.1 with | Sum.inl j => j | Sum.inr _ => i
          invFun := fun j ↦ ⟨Sum.inl j, by simp [completeBipartiteGraph]⟩
          left_inv := fun ⟨w, hw⟩ ↦ by
            cases w with
            | inl j => rfl
            | inr _ => simp [completeBipartiteGraph] at hw
          right_inv := fun _ ↦ rfl }
      simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_def, Set.toFinset_card]
      simpa using (Fintype.card_congr he).trans (Fintype.card_fin n)
  bipartiteWith :=
    { disjoint := Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨j, hj⟩ ↦ by cases hi.trans hj.symm
      mem_of_adj := fun {u v} hadj ↦ by
        cases u <;> cases v <;> simp [completeBipartiteGraph] at hadj ⊢ }
  union_XY := by
    ext x
    cases x <;> simp
  locallyPerm := by
    rw [isLocallyPerm_iff_exists]
    let x₀ : Fin n ⊕ Fin n := Sum.inl ⟨0, by omega⟩
    let y₀ : Fin n ⊕ Fin n := Sum.inr ⟨0, by omega⟩
    have hconn : (completeBipartiteGraph (Fin n) (Fin n)).Connected := by
      have hreach : ∀ v : Fin n ⊕ Fin n,
          (completeBipartiteGraph (Fin n) (Fin n)).Reachable x₀ v := by
        intro v
        cases v with
        | inl i =>
          have h1 : (completeBipartiteGraph (Fin n) (Fin n)).Adj x₀ y₀ := by
            simp [x₀, y₀, completeBipartiteGraph]
          have h2 : (completeBipartiteGraph (Fin n) (Fin n)).Adj y₀ (Sum.inl i) := by
            simp [y₀, completeBipartiteGraph]
          exact h1.reachable.trans h2.reachable
        | inr j =>
          have h1 : (completeBipartiteGraph (Fin n) (Fin n)).Adj x₀ (Sum.inr j) := by
            simp [x₀, completeBipartiteGraph]
          exact h1.reachable
      exact (connected_iff _).mpr ⟨fun u v ↦ (hreach u).symm.trans (hreach v), ⟨x₀⟩⟩
    refine ⟨hconn, ⟨fun u v ↦ ?_⟩, ⟨x₀, ?_⟩⟩
    · cases u with
      | inl i =>
        cases v with
        | inl j =>
          obtain ⟨π, hπ⟩ := MulAction.exists_smul_eq L i j
          refine ⟨⟨baseDiagIso (π.1, 1), Subgroup.mem_sup_left ⟨(π, 1), rfl⟩⟩, ?_⟩
          change Sum.inl (π • i) = Sum.inl j
          exact congrArg Sum.inl hπ
        | inr j =>
          obtain ⟨π, hπ⟩ := MulAction.exists_smul_eq L i j
          refine ⟨⟨baseFlipIso n * baseDiagIso (π.1, 1),
            (baseSubgroupG L).mul_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
              (Subgroup.mem_sup_left ⟨(π, 1), rfl⟩)⟩, ?_⟩
          change Sum.inr (π • i) = Sum.inr j
          exact congrArg Sum.inr hπ
      | inr i =>
        cases v with
        | inl j =>
          obtain ⟨π, hπ⟩ := MulAction.exists_smul_eq L i j
          refine ⟨⟨baseFlipIso n * baseDiagIso (1, π.1),
            (baseSubgroupG L).mul_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
              (Subgroup.mem_sup_left ⟨(1, π), rfl⟩)⟩, ?_⟩
          change Sum.inl (π • i) = Sum.inl j
          exact congrArg Sum.inl hπ
        | inr j =>
          obtain ⟨π, hπ⟩ := MulAction.exists_smul_eq L i j
          refine ⟨⟨baseDiagIso (1, π.1), Subgroup.mem_sup_left ⟨(1, π), rfl⟩⟩, ?_⟩
          change Sum.inr (π • i) = Sum.inr j
          exact congrArg Sum.inr hπ
    · let e₀ : (completeBipartiteGraph (Fin n) (Fin n)).neighborSet x₀ ≃ Fin n :=
        { toFun := fun w ↦ match w.1 with | Sum.inl _ => ⟨0, by omega⟩ | Sum.inr j => j
          invFun := fun j ↦ ⟨Sum.inr j, by simp [x₀, completeBipartiteGraph]⟩
          left_inv := fun ⟨w, hw⟩ ↦ by
            cases w with
            | inl _ => simp [x₀, completeBipartiteGraph] at hw
            | inr j => rfl
          right_inv := fun _ ↦ rfl }
      let ψ : MulAction.stabilizer (baseSubgroupG L) x₀ → L := fun s ↦
        ⟨e₀.permCongr (MulAction.toPerm s), by
          rcases (mem_baseSubgroupG_iff L s.1.1).mp s.1.2 with ⟨π, hπ⟩ | hsf
          · have heq : e₀.permCongr (MulAction.toPerm s) = π.2.1 := by
              apply Equiv.ext
              intro j
              simp only [Equiv.permCongr_apply, e₀, Equiv.coe_fn_mk, MulAction.toPerm_apply]
              change (match s.1.1 (Sum.inr j) with
                | Sum.inl _ => (⟨0, by omega⟩ : Fin n) | Sum.inr k => k) = π.2.1 j
              rw [← hπ]
              rfl
            rw [heq]
            exact π.2.2
          · exfalso
            have hx₀ : s.1.1 x₀ = x₀ := s.2
            obtain ⟨π, hπ⟩ := hsf
            have h1 : s.1.1 = baseDiagIso (π.1.1, π.2.1) * baseFlipIso n :=
              eq_mul_of_mul_inv_eq hπ.symm
            rw [h1] at hx₀
            simp [x₀, baseDiagIso, baseFlipIso] at hx₀⟩
      have hψ : Function.Surjective ψ := fun π ↦ by
        let g : baseSubgroupG L :=
          ⟨baseDiagIso (1, π.1), Subgroup.mem_sup_left ⟨(1, π), rfl⟩⟩
        have hgx₀ : g • x₀ = x₀ := rfl
        refine ⟨⟨g, hgx₀⟩, Subtype.ext (Equiv.ext fun _ ↦ rfl)⟩
      refine Equiv.Perm.IsPermIso.trans
        (Equiv.Perm.isPermIso_inducedPermGroup_of_surjective e₀ hψ fun s w ↦ ?_)
        ⟨by rw [MulAction.inducedPermGroup_subgroup_perm]; exact Equiv.Perm.PermIso.refl _⟩
      obtain ⟨wval, hw⟩ := w
      cases wval with
      | inl _ => simp [x₀, completeBipartiteGraph] at hw
      | inr j => rfl
  iUnion_Xpart := by
    ext x
    cases x <;> simp
  iUnion_Ypart := by
    ext x
    cases x <;> simp
  pairwiseDisjoint_Xpart i j hij := by
    simp [hij]
  pairwiseDisjoint_Ypart i j hij := by
    simp [hij]
  existsUnique_adj_Ypart := by
    rintro v ⟨i, rfl⟩ j
    refine ⟨Sum.inr j, ⟨rfl, by simp [completeBipartiteGraph]⟩, fun y ⟨hy, _⟩ ↦ hy⟩
  f_sq := Subtype.ext (baseFlipIso_mul_self n)
  f_image_Xpart _ := Set.image_singleton
  f_image_Ypart _ := Set.image_singleton
  mem_S_iff g := by
    simp only [baseSubgroupS0, Subgroup.mem_comap, Subgroup.coe_subtype]
    refine ⟨fun ⟨π, hπ⟩ ↦ ?_, fun ⟨hX, _⟩ ↦ ?_⟩
    · rw [← hπ]
      constructor
      · ext x
        cases x with
        | inl i =>
          simp only [baseDiagIso, RelIso.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inl,
            Set.mem_image, Set.mem_range, exists_exists_eq_and]
          refine ⟨fun ⟨a, ha⟩ ↦ ⟨π.1.1 a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨(π.1⁻¹).1 a, ?_⟩⟩
          · exact congrArg Sum.inl (Sum.inl.inj ha)
          · exact congrArg Sum.inl (by simp [Sum.inl.inj ha])
        | inr i =>
          simp [baseDiagIso]
      · ext x
        cases x with
        | inl i =>
          simp [baseDiagIso]
        | inr i =>
          simp only [baseDiagIso, RelIso.coe_fn_mk, Equiv.sumCongr_apply, Sum.map_inr,
            Set.mem_image, Set.mem_range, exists_exists_eq_and]
          refine ⟨fun ⟨a, ha⟩ ↦ ⟨π.2.1 a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨(π.2⁻¹).1 a, ?_⟩⟩
          · exact congrArg Sum.inr (Sum.inr.inj ha)
          · exact congrArg Sum.inr (by simp [Sum.inr.inj ha])
    · rcases (mem_baseSubgroupG_iff L g.1).mp g.2 with hS | hSf
      · exact hS
      · exfalso
        obtain ⟨π, hπ⟩ := hSf
        have h1 : g.1 = baseDiagIso (π.1.1, π.2.1) * baseFlipIso n :=
          eq_mul_of_mul_inv_eq hπ.symm
        have hmem : Sum.inl ⟨0, by omega⟩ ∈ g.1 '' Set.range Sum.inl := by
          rw [hX]; exact ⟨⟨0, by omega⟩, rfl⟩
        rcases hmem with ⟨_, ⟨x, rfl⟩, hx⟩
        rw [h1] at hx
        simp [baseDiagIso, baseFlipIso] at hx
  sup_S_zpowers_f := by
    rw [eq_top_iff]
    intro g _
    rcases (mem_baseSubgroupG_iff L g.1).mp g.2 with hS | hSf
    · exact Subgroup.mem_sup_left hS
    · have hf_mem : (⟨baseFlipIso n, Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩ :
          baseSubgroupG L) ∈ baseSubgroupS0 L ⊔
          Subgroup.zpowers ⟨baseFlipIso n, Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩ :=
        Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
      have hSf_mem : g * (⟨baseFlipIso n,
          Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩ : baseSubgroupG L)⁻¹ ∈
          baseSubgroupS0 L ⊔
          Subgroup.zpowers ⟨baseFlipIso n, Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩ :=
        Subgroup.mem_sup_left hSf
      simpa [mul_assoc] using (baseSubgroupS0 L ⊔
        Subgroup.zpowers ⟨baseFlipIso n, Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩).mul_mem
        hSf_mem hf_mem
  f_conj_S := by
    rintro s ⟨π, hπ⟩
    simp only [baseSubgroupS0, Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.coe_mul,
      Subgroup.coe_inv] at hπ ⊢
    rw [← hπ, baseFlipIso_conj_baseDiagIso]
    exact ⟨(π.2, π.1), rfl⟩
  toProd_surjective π := by
    refine ⟨⟨⟨baseDiagIso (π.1.1, π.2.1), Subgroup.mem_sup_left ⟨π, rfl⟩⟩, ⟨π, rfl⟩⟩, ?_⟩
    ext i <;> rfl
  s_image_Xpart s i := by
    obtain ⟨π, hπ⟩ := s.2
    simp only [baseSubgroupS0, Subgroup.coe_subtype] at hπ
    have h1 : (baseToProdHom L s).1 = π.1 := by
      apply Subtype.ext; apply Equiv.ext; intro j
      change (match s.1.1 (Sum.inl j) with | Sum.inl k => k | Sum.inr _ => j) = π.1.1 j
      rw [← hπ]; rfl
    rw [Set.image_singleton, Set.singleton_eq_singleton_iff, h1, ← hπ]
    rfl
  s_image_Ypart s i := by
    obtain ⟨π, hπ⟩ := s.2
    simp only [baseSubgroupS0, Subgroup.coe_subtype] at hπ
    have h2 : (baseToProdHom L s).2 = π.2 := by
      apply Subtype.ext; apply Equiv.ext; intro j
      change (match s.1.1 (Sum.inr j) with | Sum.inl _ => j | Sum.inr k => k) = π.2.1 j
      rw [← hπ]; rfl
    rw [Set.image_singleton, Set.singleton_eq_singleton_iff, h2, ← hπ]
    rfl
  exists_stabilizer_toProd := by
    rintro v ⟨i, rfl⟩ π
    let g : baseSubgroupG L := ⟨baseDiagIso (1, π.1), Subgroup.mem_sup_left ⟨(1, π), rfl⟩⟩
    refine ⟨⟨g, ⟨(1, π), rfl⟩⟩, rfl, ?_⟩
    ext j <;> rfl

end BasePair

section LiftCover

variable {n : ℕ} {L : Subgroup (Equiv.Perm (Fin n))}

/-- Lifting `BipartiteCoverData L` along the homological `ZMod m`-cover for any odd modulus `m`
and basepoint `v₀ : D.V`. -/
noncomputable def liftBipartiteCoverData (D : BipartiteCoverData L) (m : ℕ) (hm : Odd m)
    (v₀ : D.V) : BipartiteCoverData L := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  let π : D.Γ.HomologicalCoverVert m v₀ → D.V := D.Γ.homologicalCoverProj m v₀
  let G_lift : Subgroup ((D.Γ.homologicalCover m v₀) ≃g (D.Γ.homologicalCover m v₀)) :=
    D.Γ.homologicalCoverLiftSubgroup m v₀ D.G
  let Φ : G_lift →* D.G := homologicalCoverProjHom m v₀ D.connected D.G
  have hΦ_surj : Function.Surjective Φ := homologicalCoverProjHom_surjective m v₀ D.connected D.G
  let hf_spec := exists_involution_lift_of_odd m v₀ D.connected hm D.G D.f_sq
  let f_lift : G_lift := hf_spec.choose
  have hf_proj : Φ f_lift = D.f := hf_spec.choose_spec.1
  have hf_sq : f_lift * f_lift = 1 := hf_spec.choose_spec.2
  let S_lift : Subgroup G_lift := D.S.comap Φ
  let Φ_S : S_lift →* D.S :=
    { toFun := fun s ↦ ⟨Φ s.1, s.2⟩
      map_one' := Subtype.ext (map_one Φ)
      map_mul' := fun s₁ s₂ ↦ Subtype.ext (map_mul Φ s₁.1 s₂.1) }
  have hΦ_S_surj : Function.Surjective Φ_S := fun s ↦ by
    obtain ⟨φ, hφ⟩ := hΦ_surj s.1
    have hmem : φ ∈ S_lift := by rw [Subgroup.mem_comap, hφ]; exact s.2
    exact ⟨⟨φ, hmem⟩, Subtype.ext hφ⟩
  have hpre_image : ∀ (φ : G_lift) (U : Set D.V), φ.1 '' (π ⁻¹' U) = π ⁻¹' ((Φ φ).1 '' U) := by
    intro φ U
    ext p
    simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨?_, fun ⟨u, huU, hup⟩ ↦ ?_⟩
    · rintro ⟨q, hqU, rfl⟩
      refine ⟨π q, hqU, ?_⟩
      exact (homologicalCoverProj_liftSubgroup_apply m v₀ D.connected D.G φ q).symm
    · have hex : ∃ t : D.Γ.SkewChain (ZMod m),
          ∃ ht : D.Γ.skewBoundary (ZMod m) t = Pi.single ((Φ φ).1 v₀) 1 - Pi.single v₀ 1,
            φ.1 = D.Γ.homologicalCoverLiftIso m v₀ (Φ φ).1 t ht := by
        obtain ⟨g, t, ht, hφ_eq⟩ := φ.2
        have hg : g = Φ φ := by
          have hsub : φ = ⟨D.Γ.homologicalCoverLiftIso m v₀ g.1 t ht, ⟨g, t, ht, rfl⟩⟩ :=
            Subtype.ext hφ_eq
          rw [hsub, homologicalCoverProjHom_liftIso]
        subst hg
        exact ⟨t, ht, hφ_eq⟩
      let t : D.Γ.SkewChain (ZMod m) := Classical.choose hex
      have ht : D.Γ.skewBoundary (ZMod m) t = Pi.single ((Φ φ).1 v₀) 1 - Pi.single v₀ 1 :=
        (Classical.choose_spec hex).1
      have hφ_eq : φ.1 = D.Γ.homologicalCoverLiftIso m v₀ (Φ φ).1 t ht :=
        (Classical.choose_spec hex).2
      have hq_mem : (Φ φ).1.symm (π p) ∈ U := by
        rw [← hup, RelIso.symm_apply_apply]; exact huU
      let q : D.Γ.HomologicalCoverVert m v₀ :=
        ⟨((Φ φ).1.symm (π p), skewChainMap (Φ φ).1.symm (p.1.2 - t)), by
          have hsub : D.Γ.skewBoundary (ZMod m) (p.1.2 - t) =
              Pi.single p.1.1 1 - Pi.single ((Φ φ).1 v₀) 1 := by
            rw [map_sub, p.skewBoundary_snd, ht]
            abel
          rw [skewBoundary_skewChainMap_eq_sub_single (Φ φ).1.symm hsub]
          have hsymm_v₀ : (Φ φ).1.symm ((Φ φ).1 v₀) = v₀ := (Φ φ).1.symm_apply_apply v₀
          rw [hsymm_v₀]
          rfl⟩
      refine ⟨q, hq_mem, ?_⟩
      rw [hφ_eq]
      refine HomologicalCoverVert.ext ((Φ φ).1.apply_symm_apply (π p)) ?_
      change skewChainMap (Φ φ).1 (skewChainMap (Φ φ).1.symm (p.1.2 - t)) + t = p.1.2
      have hcomp : skewChainMap (Φ φ).1 (skewChainMap (Φ φ).1.symm (p.1.2 - t)) = p.1.2 - t := by
        rw [← skewChainMap_mul]
        have hmul1 : (Φ φ).1 * (Φ φ).1.symm = 1 := by
          ext x; exact (Φ φ).1.apply_symm_apply x
        rw [hmul1, skewChainMap_one]
        rfl
      rw [hcomp, sub_add_cancel]
  exact
    { V := D.Γ.HomologicalCoverVert m v₀
      Γ := D.Γ.homologicalCover m v₀
      G := G_lift
      X := π ⁻¹' D.X
      Y := π ⁻¹' D.Y
      Xpart := fun i ↦ π ⁻¹' (D.Xpart i)
      Ypart := fun i ↦ π ⁻¹' (D.Ypart i)
      f := f_lift
      S := S_lift
      toProd := D.toProd.comp Φ_S
      connected := D.connected.homologicalCover m v₀
      regular := D.regular.homologicalCover
      bipartiteWith := D.bipartiteWith.homologicalCover m v₀
      union_XY := by rw [← Set.preimage_union, D.union_XY, Set.preimage_univ]
      locallyPerm := by
        rw [isLocallyPerm_iff_exists]
        have : MulAction.IsPretransitive D.G D.V := D.locallyPerm.isPretransitive
        let p₀ : D.Γ.HomologicalCoverVert m v₀ := D.Γ.homologicalCoverBasepoint m v₀
        refine ⟨D.connected.homologicalCover m v₀,
          isPretransitive_homologicalCoverLiftSubgroup D.Γ m v₀ D.G, ⟨p₀, ?_⟩⟩
        let e : (D.Γ.homologicalCover m v₀).neighborSet p₀ ≃ D.Γ.neighborSet v₀ :=
          D.Γ.homologicalCoverNeighborEquiv m v₀ p₀
        let ψ : MulAction.stabilizer G_lift p₀ → MulAction.stabilizer D.G v₀ :=
          homologicalCoverStabilizerMulEquiv m v₀ D.connected D.G p₀
        have hψ : Function.Surjective ψ :=
          (homologicalCoverStabilizerMulEquiv m v₀ D.connected D.G p₀).surjective
        refine Equiv.Perm.IsPermIso.trans
          (Equiv.Perm.isPermIso_inducedPermGroup_of_surjective e hψ fun s w ↦ ?_)
          (D.locallyPerm.isPermIso_localPermGroup v₀)
        exact Subtype.ext
          (homologicalCoverNeighborEquiv_stabilizer_apply m v₀ D.connected D.G p₀ s w)
      iUnion_Xpart := by rw [← Set.preimage_iUnion, D.iUnion_Xpart]
      iUnion_Ypart := by rw [← Set.preimage_iUnion, D.iUnion_Ypart]
      pairwiseDisjoint_Xpart := fun i j hij ↦ (D.pairwiseDisjoint_Xpart hij).preimage π
      pairwiseDisjoint_Ypart := fun i j hij ↦ (D.pairwiseDisjoint_Ypart hij).preimage π
      existsUnique_adj_Ypart := fun p hp i ↦
        existsUnique_mem_preimage_and_homologicalCover_adj (D.existsUnique_adj_Ypart (π p) hp i)
      f_sq := hf_sq
      f_image_Xpart := fun i ↦ by rw [hpre_image, hf_proj, D.f_image_Xpart]
      f_image_Ypart := fun i ↦ by rw [hpre_image, hf_proj, D.f_image_Ypart]
      mem_S_iff := fun φ ↦ by
        rw [Subgroup.mem_comap, D.mem_S_iff, hpre_image, hpre_image]
        have hπ_surj : Function.Surjective π := homologicalCoverProj_surjective m v₀ D.connected
        exact ⟨fun ⟨hX, hY⟩ ↦ ⟨congrArg (Set.preimage π) hX, congrArg (Set.preimage π) hY⟩,
          fun ⟨hX, hY⟩ ↦ ⟨hπ_surj.preimage_injective hX, hπ_surj.preimage_injective hY⟩⟩
      sup_S_zpowers_f := sup_zpowers_lift_eq_top m v₀ D.connected D.G D.S hf_proj D.sup_S_zpowers_f
      f_conj_S := fun s hs ↦ by
        rw [Subgroup.mem_comap, map_mul, map_mul, map_inv, hf_proj]
        exact D.f_conj_S (Φ s) hs
      toProd_surjective := D.toProd_surjective.comp hΦ_S_surj
      s_image_Xpart := fun s i ↦ by
        rw [hpre_image]
        exact congrArg (Set.preimage π) (D.s_image_Xpart (Φ_S s) i)
      s_image_Ypart := fun s i ↦ by
        rw [hpre_image]
        exact congrArg (Set.preimage π) (D.s_image_Ypart (Φ_S s) i)
      exists_stabilizer_toProd := fun p hp πL ↦ by
        obtain ⟨s₀, hs₀_fix, hs₀_prod⟩ := D.exists_stabilizer_toProd (π p) hp πL
        let g_stab : MulAction.stabilizer D.G (π p) := ⟨s₀.1, hs₀_fix⟩
        let φ_stab : MulAction.stabilizer G_lift p :=
          (homologicalCoverStabilizerMulEquiv m v₀ D.connected D.G p).symm g_stab
        have hφ_proj : Φ φ_stab.1 = s₀.1 := by
          have h1 := (homologicalCoverStabilizerMulEquiv m v₀ D.connected D.G p).apply_symm_apply
            g_stab
          exact congrArg Subtype.val h1
        have hφ_mem : φ_stab.1 ∈ S_lift := by
          rw [Subgroup.mem_comap, hφ_proj]; exact s₀.2
        refine ⟨⟨φ_stab.1, hφ_mem⟩, φ_stab.2, ?_⟩
        have hs_eq : Φ_S ⟨φ_stab.1, hφ_mem⟩ = s₀ := Subtype.ext hφ_proj
        change D.toProd (Φ_S ⟨φ_stab.1, hφ_mem⟩) = (1, πL)
        rw [hs_eq, hs₀_prod] }

/-- **Lemma 2.1 (`\label{Gamma}`)**: for every $n \ge 2$, every transitive permutation group
$L \le \mathrm{Perm}(\mathrm{Fin}\, n)$, and every bound $M \in \mathbb{N}$, there exists a
finite graph-group pair $(\Gamma, G)$ with $|V(\Gamma)| \ge M$ satisfying all conditions (1)–(5)
of Lemma 2.1. -/
theorem exists_bipartiteCoverData_large {n : ℕ} (hn : 2 ≤ n)
    (L : Subgroup (Equiv.Perm (Fin n))) [MulAction.IsPretransitive L (Fin n)] (M : ℕ) :
    ∃ D : BipartiteCoverData L, M ≤ Fintype.card D.V := by
  let D₀ := baseBipartiteCoverData L hn
  obtain ⟨p, hpM, hp_prime⟩ := Nat.exists_infinite_primes (max M 3)
  have hp_ge3 : 3 ≤ p := (le_max_right M 3).trans hpM
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  have : NeZero p := ⟨by omega⟩
  let v₀ : Fin n ⊕ Fin n := Sum.inl ⟨0, by omega⟩
  refine ⟨liftBipartiteCoverData D₀ p hp_odd v₀, ?_⟩
  change M ≤ Fintype.card (D₀.Γ.HomologicalCoverVert p v₀)
  rw [card_homologicalCoverVert D₀.connected p v₀]
  have hV0 : Fintype.card D₀.V = 2 * n := by
    change Fintype.card (Fin n ⊕ Fin n) = 2 * n
    simp [two_mul]
  have hE0 : D₀.Γ.edgeFinset.card = n * n := by
    have h2 : 2 * D₀.Γ.edgeFinset.card = 2 * (n * n) := by
      rw [← D₀.Γ.sum_degrees_eq_twice_card_edges]
      have hdeg : ∀ v : D₀.V, D₀.Γ.degree v = n := D₀.regular
      simp_rw [hdeg, Finset.sum_const, Finset.card_univ, hV0, smul_eq_mul]
      ring
    exact Nat.mul_left_cancel Nat.zero_lt_two h2
  have hexp_pos : 1 ≤ D₀.Γ.edgeFinset.card + 1 - Fintype.card D₀.V := by
    rw [hE0, hV0]
    have h2n : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
    omega
  have hp_le_pow : p ≤ p ^ (D₀.Γ.edgeFinset.card + 1 - Fintype.card D₀.V) :=
    le_self_pow₀ (by omega) (by omega)
  have hV0_pos : 1 ≤ Fintype.card D₀.V := by rw [hV0]; omega
  calc
    M ≤ p := (le_max_left M 3).trans hpM
    _ ≤ p ^ (D₀.Γ.edgeFinset.card + 1 - Fintype.card D₀.V) := hp_le_pow
    _ = 1 * p ^ (D₀.Γ.edgeFinset.card + 1 - Fintype.card D₀.V) := (one_mul _).symm
    _ ≤ Fintype.card D₀.V * p ^ (D₀.Γ.edgeFinset.card + 1 - Fintype.card D₀.V) :=
      Nat.mul_le_mul_right _ hV0_pos

end LiftCover

end Papers.arxiv_2508_12588
