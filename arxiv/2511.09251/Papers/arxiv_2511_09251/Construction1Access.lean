module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Ma, Qifu Tyler Sun, Shaoteng Liu,
   and Liyang Zhou, "Generic Construction of Optimal-Access Binary MDS Array Codes with Smaller
   Sub-packetization", arXiv:2511.09251 (v1, 2025), https://arxiv.org/abs/2511.09251.
   Original paper copyright (c) 2025 Lan Ma, Qifu Tyler Sun, Shaoteng Liu, and Liyang Zhou,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_09251.Construction1

/-!
# Optimal Access Property of Generic Construction 1

This module formalizes the single-node direct-access repair scheme and optimal access bandwidth
of Generic Construction 1 in Lan Ma, Qifu Tyler Sun, Shaoteng Liu,
and Liyang Zhou, *"Generic Construction of Optimal-Access Binary MDS Array Codes with Smaller
Sub-packetization"* (`arXiv:2511.09251v1`), proving Theorem 6 and Theorem 3 under
standard Lean axioms.

## Main declarations

- `code1ChunkIndices`, `code1ChunkIndices_def`, `mem_code1ChunkIndices`,
  `card_code1ChunkIndices`, `card_code1ChunkIndices_eq_div`: the set of `l' / s` chunk indices
  `a` satisfying `a_{j / s} = j % s`.
- `code1AccessedCoords`, `code1AccessedCoords_def`, `mem_code1AccessedCoords`,
  `card_code1AccessedCoords`, `card_code1AccessedCoords_eq_div`, `code1_access_bandwidth_eq`:
  the raw subpacket coordinates read from each helper node (`l / s` symbols per helper).
- `code1GroupNode`, `code1GroupNodes`, `code1OtherNodes`, `code1HelperFinset`: the node group
  `\mathcal{N}^{(v)}`, its complement `\bar{\mathcal{N}}^{(v)}`, and the `d = k + s - 1` helper
  node set `\bar{\mathcal{G}}^{(v, u)}` consisting of `s - 1` designated in-group helpers and
  `k` freely chosen out-of-group helpers.
- `code1AccessColSet`, `card_code1AccessColSet_ge`, `exists_card_code1AccessColSet_eq`: the
  unreduced syntactic column-index set `\mathcal{U}_1^{(a)}` for single-node repair and its
  minimum cardinality `r`.
- `code1_hasLinearDirectAccessRepair`, `code1_hasDirectAccessRepair`: exact linear and general
  direct-access recovery of any failed node `j` from any helper set `\bar{\mathcal{G}}^{(v, u)}`.
- `code1_isOptimalAccessNode`, `code1_hasOptimalAccessBandwidth`,
  `code1_optimalAccess_designated_free`: optimal access bandwidth of `\mathcal{C}_1` with
  `d = k + s - 1` helpers (`s - 1` designated and `k` freely selected).

## Source correspondence

- Compiled TeX source:
  - Section III-A, Theorem 3 (`\label{theorem:optimal-access}`, lines 309–312):
    `code1_hasOptimalAccessBandwidth`, `code1_optimalAccess_designated_free`.
  - Section III-C (`\label{subsec:optaccess-C1}`, `\eqref{eqn:M_coordinate}`,
    `\eqref{eqn: def_idx_G}`, Theorem 6 `\label{theorem:Cons2-access-repair}`, lines 577–621):
    `code1ChunkIndices`, `code1AccessedCoords`, `code1GroupNodes`, `code1OtherNodes`,
    `code1HelperFinset`, `code1_hasLinearDirectAccessRepair`, `code1_hasDirectAccessRepair`.
  - Appendix C (`\label{appendix:proof-Cons2-access-repair}`, `\eqref{eqn:M-optimal-access}`,
    lines 971–1107): `code1AccessColSet`, `card_code1AccessColSet_ge`,
    `exists_card_code1AccessColSet_eq`, and the strong-induction proof of
    `code1_hasLinearDirectAccessRepair`.

## Formalization Notes

None. As in Lemma 4 (`Construction1MDS.lean`), `\mathcal{U}_1^{(a)}` is formalized as the
syntactic unreduced column-index set in `{0, ..., (g + 1) s - 1}` so that wrapped columns in
the final group preserve `|\mathcal{U}_1^{(a)}| \ge r` with minimum `r`.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2511_09251

/-! ### 1. Helper Node Sets and Accessed Subpacket Coordinates -/

section HelperSetsAndCoords

/-- Chunk indices `a : Fin (code1GridLen k r s)` whose `(j / s)`-th base-`s` digit equals
`j % s`. -/
def code1ChunkIndices (k r s : ℕ) (j : Fin (k + r)) : Finset (Fin (code1GridLen k r s)) :=
  Finset.univ.filter fun a : Fin (code1GridLen k r s) ↦ sDigit s a.1 (j.1 / s) = j.1 % s

/-- Defining formula for `code1ChunkIndices`. -/
theorem code1ChunkIndices_def (k r s : ℕ) (j : Fin (k + r)) :
    code1ChunkIndices k r s j =
      Finset.univ.filter fun a : Fin (code1GridLen k r s) ↦ sDigit s a.1 (j.1 / s) = j.1 % s := by
  rfl

/-- Membership criterion for `code1ChunkIndices`. -/
@[simp, grind =]
theorem mem_code1ChunkIndices {k r s : ℕ} {j : Fin (k + r)} {a : Fin (code1GridLen k r s)} :
    a ∈ code1ChunkIndices k r s j ↔ sDigit s a.1 (j.1 / s) = j.1 % s := by
  simp [code1ChunkIndices]

/-- Each helper node accesses `s ^ (code1Exponent k r s - 1)` data chunks during repair of `j`. -/
theorem card_code1ChunkIndices {k r s : ℕ} (hs : 1 ≤ s) (j : Fin (k + r)) :
    (code1ChunkIndices k r s j).card = s ^ (code1Exponent k r s - 1) :=
  sDigit_filter_card hs ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩ ⟨j.1 % s, Nat.mod_lt j.1 hs⟩

/-- Multiplying the accessed chunk count by `s` gives the total grid length `code1GridLen k r s`. -/
theorem mul_card_code1ChunkIndices {k r s : ℕ} (hs : 1 ≤ s) (j : Fin (k + r)) :
    s * (code1ChunkIndices k r s j).card = code1GridLen k r s := by
  have ht : 0 < code1Exponent k r s :=
    lt_of_le_of_lt (Nat.zero_le _) (div_lt_code1Exponent hs j.2)
  rw [card_code1ChunkIndices hs j, code1GridLen_def, ← pow_succ']
  congr 1; omega

/-- The accessed chunk count equals `code1GridLen k r s / s`. -/
theorem card_code1ChunkIndices_eq_div {k r s : ℕ} (hs : 1 ≤ s) (j : Fin (k + r)) :
    (code1ChunkIndices k r s j).card = code1GridLen k r s / s :=
  (Nat.div_eq_of_eq_mul_right hs (mul_card_code1ChunkIndices hs j).symm).symm

/-- Raw subpacket coordinates `x : Fin (code1Subpacket k r s m)` belonging to the chunks in
`code1ChunkIndices k r s j`. -/
def code1AccessedCoords (k r s m : ℕ) (j : Fin (k + r)) :
    Set (Fin (code1Subpacket k r s m)) :=
  {x | sDigit s ((eBlock m (code1GridLen k r s)).symm x).1.1 (j.1 / s) = j.1 % s}

/-- Defining formula for `code1AccessedCoords`. -/
theorem code1AccessedCoords_def (k r s m : ℕ) (j : Fin (k + r)) :
    code1AccessedCoords k r s m j =
      {x | sDigit s ((eBlock m (code1GridLen k r s)).symm x).1.1 (j.1 / s) = j.1 % s} := by
  rfl

/-- Membership criterion for `code1AccessedCoords`. -/
@[simp, grind =]
theorem mem_code1AccessedCoords {k r s m : ℕ} {j : Fin (k + r)}
    {x : Fin (code1Subpacket k r s m)} :
    x ∈ code1AccessedCoords k r s m j ↔
      sDigit s ((eBlock m (code1GridLen k r s)).symm x).1.1 (j.1 / s) = j.1 % s := by
  exact Iff.rfl

/-- Flattened coordinate `eBlock m l' (a, p)` lies in `code1AccessedCoords` iff chunk `a` has
`(j / s)`-th digit `j % s`. -/
@[simp]
theorem eBlock_mem_code1AccessedCoords {k r s m : ℕ} {j : Fin (k + r)}
    (a : Fin (code1GridLen k r s)) (p : Fin m) :
    (eBlock m (code1GridLen k r s) (a, p) : Fin (code1Subpacket k r s m)) ∈
        code1AccessedCoords k r s m j ↔
      sDigit s a.1 (j.1 / s) = j.1 % s := by
  change sDigit s ((eBlock m (code1GridLen k r s)).symm
      (eBlock m (code1GridLen k r s) (a, p))).1.1 (j.1 / s) = j.1 % s ↔ _
  rw [(eBlock m (code1GridLen k r s)).symm_apply_apply]

/-- Number of raw symbols accessed from a single helper node during repair of `j`. -/
theorem card_code1AccessedCoords {k r s m : ℕ} (hs : 1 ≤ s) (j : Fin (k + r)) :
    Nat.card (code1AccessedCoords k r s m j) = m * s ^ (code1Exponent k r s - 1) := by
  let e : code1AccessedCoords k r s m j ≃ code1ChunkIndices k r s j × Fin m :=
    { toFun := fun x ↦
        (⟨((eBlock m (code1GridLen k r s)).symm x.1).1, mem_code1ChunkIndices.mpr x.2⟩,
         ((eBlock m (code1GridLen k r s)).symm x.1).2)
      invFun := fun p ↦
        ⟨eBlock m (code1GridLen k r s) (p.1.1, p.2),
         (eBlock_mem_code1AccessedCoords p.1.1 p.2).mpr (mem_code1ChunkIndices.mp p.1.2)⟩
      left_inv := fun x ↦ Subtype.ext ((eBlock m (code1GridLen k r s)).apply_symm_apply x.1)
      right_inv := fun p ↦ by
        rcases p with ⟨⟨a, ha⟩, q⟩
        ext <;> simp }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.card_eq_fintype_card, Fintype.card_fin, card_code1ChunkIndices hs j, mul_comm]

/-- Multiplying the per-helper accessed symbol count by `s` recovers the sub-packetization `l`. -/
theorem mul_card_code1AccessedCoords {k r s m : ℕ} (hs : 1 ≤ s) (j : Fin (k + r)) :
    s * Nat.card (code1AccessedCoords k r s m j) = code1Subpacket k r s m := by
  rw [card_code1AccessedCoords hs j, ← mul_left_comm, ← card_code1ChunkIndices hs j,
    mul_card_code1ChunkIndices hs j, code1Subpacket_def]

/-- Each helper node accesses `code1Subpacket k r s m / s` symbols during repair of `j`. -/
theorem card_code1AccessedCoords_eq_div {k r s m : ℕ} (hs : 1 ≤ s) (j : Fin (k + r)) :
    Nat.card (code1AccessedCoords k r s m j) = code1Subpacket k r s m / s :=
  (Nat.div_eq_of_eq_mul_right hs (mul_card_code1AccessedCoords hs j).symm).symm

/-- Cut-set identity `(d - k + 1) * (d * (l / s)) = d * l` for `d = k + s - 1`. -/
theorem code1_access_bandwidth_eq {k r s m : ℕ} (hs : 1 ≤ s) (j : Fin (k + r)) :
    ((k + s - 1) - k + 1) * ((k + s - 1) * Nat.card (code1AccessedCoords k r s m j)) =
      (k + s - 1) * code1Subpacket k r s m := by
  have hd : (k + s - 1) - k + 1 = s := by omega
  rw [hd, ← mul_left_comm, mul_card_code1AccessedCoords hs j]

/-- The `w`-th node index `((j / s) * s + w) % (k + r)` in the `s`-element group of `j`. -/
def code1GroupNode (k r s : ℕ) (j : Fin (k + r)) (w : Fin s) : Fin (k + r) :=
  ⟨((j.1 / s) * s + w.1) % (k + r), Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩

/-- Defining formula for `code1GroupNode`. -/
theorem code1GroupNode_def (k r s : ℕ) (j : Fin (k + r)) (w : Fin s) :
    code1GroupNode k r s j w =
      ⟨((j.1 / s) * s + w.1) % (k + r), Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ := by
  rfl

/-- Underlying natural number of `code1GroupNode`. -/
@[simp, grind =]
theorem code1GroupNode_val (k r s : ℕ) (j : Fin (k + r)) (w : Fin s) :
    (code1GroupNode k r s j w).1 = ((j.1 / s) * s + w.1) % (k + r) := by
  rfl

/-- When `s ≤ r`, `code1GroupNode k r s j` embeds `Fin s` injectively into `Fin (k + r)`. -/
theorem code1GroupNode_injective {k r s : ℕ} (hsr : s ≤ r) (j : Fin (k + r)) :
    Function.Injective (code1GroupNode k r s j) := by
  intro w₁ w₂ heq
  replace heq : ((j.1 / s) * s + w₁.1) % (k + r) = ((j.1 / s) * s + w₂.1) % (k + r) :=
    congrArg Fin.val heq
  ext
  wlog hle : w₁.1 ≤ w₂.1 generalizing w₁ w₂
  · exact (this heq.symm (by omega)).symm
  set base := (j.1 / s) * s
  set n := k + r
  have h1 := Nat.div_add_mod (base + w₁.1) n
  have h2 := Nat.div_add_mod (base + w₂.1) n
  have hdiv_le : (base + w₁.1) / n ≤ (base + w₂.1) / n :=
    Nat.div_le_div_right (Nat.add_le_add_left hle base)
  rcases eq_or_lt_of_le hdiv_le with hdiv_eq | hdiv_lt
  · rw [hdiv_eq, heq] at h1
    omega
  · exfalso
    have hmul_le : n * ((base + w₁.1) / n) + n ≤ n * ((base + w₂.1) / n) := by
      have := Nat.mul_le_mul_left n hdiv_lt
      rwa [Nat.mul_succ] at this
    have hw₂ : w₂.1 < s := w₂.2
    omega

/-- The `s`-node group `\mathcal{N}^{(v)}` associated with `j` (`v = j / s`). -/
def code1GroupNodes (k r s : ℕ) (j : Fin (k + r)) : Finset (Fin (k + r)) :=
  Finset.univ.image (code1GroupNode k r s j)

/-- Defining formula for `code1GroupNodes`. -/
theorem code1GroupNodes_def (k r s : ℕ) (j : Fin (k + r)) :
    code1GroupNodes k r s j = Finset.univ.image (code1GroupNode k r s j) := by
  rfl

/-- Membership criterion for `code1GroupNodes`. -/
@[simp, grind =]
theorem mem_code1GroupNodes {k r s : ℕ} {j p : Fin (k + r)} :
    p ∈ code1GroupNodes k r s j ↔ ∃ w : Fin s, code1GroupNode k r s j w = p := by
  simp [code1GroupNodes]

/-- When `s ≤ r`, `code1GroupNodes k r s j` has cardinality `s`. -/
theorem card_code1GroupNodes {k r s : ℕ} (hsr : s ≤ r) (j : Fin (k + r)) :
    (code1GroupNodes k r s j).card = s := by
  rw [code1GroupNodes_def, Finset.card_image_of_injective _ (code1GroupNode_injective hsr j),
    Finset.card_fin]

/-- Node `j` belongs to its own group `code1GroupNodes k r s j`. -/
theorem mem_code1GroupNodes_self {k r s : ℕ} (hs : 1 ≤ s) (j : Fin (k + r)) :
    j ∈ code1GroupNodes k r s j := by
  rw [mem_code1GroupNodes]
  refine ⟨⟨j.1 % s, Nat.mod_lt j.1 hs⟩, Fin.ext ?_⟩
  have hdiv : (j.1 / s) * s + j.1 % s = j.1 := by rw [mul_comm]; exact Nat.div_add_mod j.1 s
  simp [hdiv, Nat.mod_eq_of_lt j.2]

/-- Removing `j` from `code1GroupNodes k r s j` leaves `s - 1` designated helpers. -/
theorem card_code1GroupNodes_erase {k r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) (j : Fin (k + r)) :
    ((code1GroupNodes k r s j).erase j).card = s - 1 := by
  rw [Finset.card_erase_of_mem (mem_code1GroupNodes_self hs j), card_code1GroupNodes hsr j]

/-- Complement node set `\bar{\mathcal{N}}^{(v)} = Finset.univ \ code1GroupNodes k r s j`. -/
def code1OtherNodes (k r s : ℕ) (j : Fin (k + r)) : Finset (Fin (k + r)) :=
  Finset.univ \ code1GroupNodes k r s j

/-- Defining formula for `code1OtherNodes`. -/
theorem code1OtherNodes_def (k r s : ℕ) (j : Fin (k + r)) :
    code1OtherNodes k r s j = Finset.univ \ code1GroupNodes k r s j := by
  rfl

/-- Membership criterion for `code1OtherNodes`. -/
@[simp, grind =]
theorem mem_code1OtherNodes {k r s : ℕ} {j p : Fin (k + r)} :
    p ∈ code1OtherNodes k r s j ↔ p ∉ code1GroupNodes k r s j := by
  simp [code1OtherNodes]

/-- `code1OtherNodes` and `code1GroupNodes` are disjoint. -/
theorem disjoint_code1OtherNodes_code1GroupNodes (k r s : ℕ) (j : Fin (k + r)) :
    Disjoint (code1OtherNodes k r s j) (code1GroupNodes k r s j) :=
  Finset.sdiff_disjoint

/-- No node in `code1OtherNodes k r s j` shares quotient `q / s = j / s` with `j`. -/
theorem div_ne_of_mem_code1OtherNodes {k r s : ℕ} (hs : 1 ≤ s) {j q : Fin (k + r)}
    (hq : q ∈ code1OtherNodes k r s j) :
    q.1 / s ≠ j.1 / s := by
  intro hdiv
  apply mem_code1OtherNodes.mp hq
  rw [mem_code1GroupNodes]
  refine ⟨⟨q.1 % s, Nat.mod_lt q.1 hs⟩, Fin.ext ?_⟩
  have hq_eq : (j.1 / s) * s + q.1 % s = q.1 := by
    rw [← hdiv, mul_comm]; exact Nat.div_add_mod q.1 s
  simp [hq_eq, Nat.mod_eq_of_lt q.2]

/-- When `s ≤ r`, `code1OtherNodes k r s j` has cardinality `k + r - s`. -/
theorem card_code1OtherNodes {k r s : ℕ} (hsr : s ≤ r) (j : Fin (k + r)) :
    (code1OtherNodes k r s j).card = k + r - s := by
  rw [code1OtherNodes_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, card_code1GroupNodes hsr j]

/-- When `s ≤ r`, `code1OtherNodes k r s j` contains at least one `k`-element subset `G`. -/
theorem exists_subset_code1OtherNodes_card {k r s : ℕ} (hsr : s ≤ r) (j : Fin (k + r)) :
    ∃ G ⊆ code1OtherNodes k r s j, G.card = k :=
  Finset.exists_subset_card_eq (by rw [card_code1OtherNodes hsr j]; omega)

/-- The `d = k + s - 1` helper node set `G ∪ (code1GroupNodes k r s j \ {j})` combining `k`
freely chosen nodes `G` from `code1OtherNodes` with the `s - 1` designated helpers in `j`'s
group. -/
def code1HelperFinset (k r s : ℕ) (j : Fin (k + r)) (G : Finset (Fin (k + r))) :
    Finset (Fin (k + r)) :=
  G ∪ (code1GroupNodes k r s j).erase j

/-- Defining formula for `code1HelperFinset`. -/
theorem code1HelperFinset_def (k r s : ℕ) (j : Fin (k + r)) (G : Finset (Fin (k + r))) :
    code1HelperFinset k r s j G = G ∪ (code1GroupNodes k r s j).erase j := by
  rfl

/-- Membership criterion for `code1HelperFinset`. -/
@[simp, grind =]
theorem mem_code1HelperFinset {k r s : ℕ} {j p : Fin (k + r)} {G : Finset (Fin (k + r))} :
    p ∈ code1HelperFinset k r s j G ↔ p ∈ G ∨ p ∈ (code1GroupNodes k r s j).erase j :=
  Finset.mem_union

/-- Failed node `j` does not belong to `code1HelperFinset k r s j G` when
`G ⊆ code1OtherNodes k r s j`. -/
theorem notMem_code1HelperFinset_self {k r s : ℕ} (hs : 1 ≤ s) {j : Fin (k + r)}
    {G : Finset (Fin (k + r))} (hG : G ⊆ code1OtherNodes k r s j) :
    j ∉ code1HelperFinset k r s j G := by
  rw [mem_code1HelperFinset]
  rintro (hjG | hjE)
  · exact (mem_code1OtherNodes.mp (hG hjG)) (mem_code1GroupNodes_self hs j)
  · exact (Finset.mem_erase.mp hjE).1 rfl

/-- For any `G ⊆ code1OtherNodes k r s j` with `G.card = k`, `code1HelperFinset k r s j G` has
cardinality `k + s - 1`. -/
theorem card_code1HelperFinset {k r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) {j : Fin (k + r)}
    {G : Finset (Fin (k + r))} (hG : G ⊆ code1OtherNodes k r s j) (hGcard : G.card = k) :
    (code1HelperFinset k r s j G).card = k + s - 1 := by
  have hdisj : Disjoint G ((code1GroupNodes k r s j).erase j) :=
    Disjoint.mono hG (Finset.erase_subset j _) (disjoint_code1OtherNodes_code1GroupNodes k r s j)
  rw [code1HelperFinset_def, Finset.card_union_of_disjoint hdisj, hGcard,
    card_code1GroupNodes_erase hs hsr j]
  omega

/-- Set `ncard` version of `card_code1HelperFinset`. -/
theorem ncard_coe_code1HelperFinset {k r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) {j : Fin (k + r)}
    {G : Finset (Fin (k + r))} (hG : G ⊆ code1OtherNodes k r s j) (hGcard : G.card = k) :
    (↑(code1HelperFinset k r s j G) : Set (Fin (k + r))).ncard = k + s - 1 := by
  rw [Set.ncard_coe_finset, card_code1HelperFinset hs hsr hG hGcard]

end HelperSetsAndCoords

/-! ### 2. Single-Node Direct-Access Recovery (Appendix C & Theorem 6) -/

section DirectAccessRepair

private lemma mul_add_div_eq {q s w : ℕ} (hs : 1 ≤ s) (hw : w < s) :
    (q * s + w) / s = q := by
  rw [add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hw, zero_add]

private lemma fin_eq_of_div_mod_eq {n s : ℕ} {p q : Fin n}
    (hd : p.1 / s = q.1 / s) (hm : p.1 % s = q.1 % s) : p = q :=
  Fin.ext (by rw [← Nat.div_add_mod p.1 s, ← Nat.div_add_mod q.1 s, hd, hm])

private def gridReplace {k r s : ℕ} (hs : 1 ≤ s) (a : Fin (code1GridLen k r s))
    (p : Fin (k + r)) (w : Fin s) : Fin (code1GridLen k r s) :=
  ⟨replaceDigit s a.1 (p.1 / s) w.1, replaceDigit_lt a.2 (div_lt_code1Exponent hs p.2) w.2⟩

private lemma gridReplace_sDigit_self {k r s : ℕ} (hs : 1 ≤ s) (a : Fin (code1GridLen k r s))
    (p : Fin (k + r)) (w : Fin s) :
    sDigit s (gridReplace hs a p w).1 (p.1 / s) = w.1 :=
  sDigit_replaceDigit_self w.2

private lemma gridReplace_sDigit_ne {k r s : ℕ} (hs : 1 ≤ s) (a : Fin (code1GridLen k r s))
    (p : Fin (k + r)) {v' : ℕ} (hne : v' ≠ p.1 / s) (w : Fin s) :
    sDigit s (gridReplace hs a p w).1 v' = sDigit s a.1 v' :=
  sDigit_replaceDigit_ne hne w.2

/-- Unreduced syntactic column-index set `\mathcal{U}_1^{(a)}` associated with row `a` for failed
node `j` and non-participating node set `Jset`. -/
def code1AccessColSet (k r s : ℕ) (j : Fin (k + r)) (Jset : Finset (Fin (k + r)))
    (a : Fin (code1GridLen k r s)) : Finset ℕ :=
  (Finset.range s).image (fun w ↦ (j.1 / s) * s + w) ∪
    Jset.biUnion fun q ↦
      if sDigit s a.1 (q.1 / s) = q.1 % s then
        (Finset.range s).image (fun w ↦ (q.1 / s) * s + w)
      else
        {q.1}

/-- Defining formula for `code1AccessColSet`. -/
theorem code1AccessColSet_def (k r s : ℕ) (j : Fin (k + r)) (Jset : Finset (Fin (k + r)))
    (a : Fin (code1GridLen k r s)) :
    code1AccessColSet k r s j Jset a =
      (Finset.range s).image (fun w ↦ (j.1 / s) * s + w) ∪
        Jset.biUnion fun q ↦
          if sDigit s a.1 (q.1 / s) = q.1 % s then
            (Finset.range s).image (fun w ↦ (q.1 / s) * s + w)
          else
            {q.1} := by
  rfl

private lemma base_subset_code1AccessColSet {k r s : ℕ} (hs : 1 ≤ s) (j : Fin (k + r))
    (Jset : Finset (Fin (k + r))) (a : Fin (code1GridLen k r s)) :
    (Finset.range s).image (fun w ↦ (j.1 / s) * s + w) ∪ Jset.image Fin.val ⊆
      code1AccessColSet k r s j Jset a := by
  intro x hx
  rw [code1AccessColSet_def, Finset.mem_union]
  rcases Finset.mem_union.mp hx with hxj | hxq
  · exact Or.inl hxj
  · obtain ⟨q, hqJ, rfl⟩ := Finset.mem_image.mp hxq
    refine Or.inr (Finset.mem_biUnion.mpr ⟨q, hqJ, ?_⟩)
    split_ifs
    · refine Finset.mem_image.mpr ⟨q.1 % s, Finset.mem_range.mpr (Nat.mod_lt q.1 hs), ?_⟩
      rw [mul_comm]; exact Nat.div_add_mod q.1 s
    · exact Finset.mem_singleton_self q.1

private lemma card_base_access_set {k r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) {j : Fin (k + r)}
    {Jset : Finset (Fin (k + r))} (hJsub : Jset ⊆ code1OtherNodes k r s j)
    (hJcard : Jset.card = r - s) :
    ((Finset.range s).image (fun w ↦ (j.1 / s) * s + w) ∪ Jset.image Fin.val).card = r := by
  have hdisj :
      Disjoint ((Finset.range s).image fun w ↦ (j.1 / s) * s + w) (Jset.image Fin.val) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨q, hqJ, hqval⟩ := Finset.mem_image.mp hx2
    refine div_ne_of_mem_code1OtherNodes hs (hJsub hqJ) ?_
    rw [hqval, mul_add_div_eq hs (Finset.mem_range.mp hw)]
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b hab ↦ by omega), Finset.card_range,
    Finset.card_image_of_injective _ Fin.val_injective, hJcard]
  omega

/-- Every row `a` satisfies `r ≤ (code1AccessColSet k r s j Jset a).card` when `Jset` consists of
`r - s` nodes outside `code1GroupNodes k r s j`. -/
theorem card_code1AccessColSet_ge {k r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) {j : Fin (k + r)}
    {Jset : Finset (Fin (k + r))} (hJsub : Jset ⊆ code1OtherNodes k r s j)
    (hJcard : Jset.card = r - s) (a : Fin (code1GridLen k r s)) :
    r ≤ (code1AccessColSet k r s j Jset a).card :=
  (card_base_access_set hs hsr hJsub hJcard).symm.le.trans
    (Finset.card_le_card (base_subset_code1AccessColSet hs j Jset a))

private lemma build_sDigit_tuple {s : ℕ} (hs : 1 ≤ s) :
    ∀ (t : ℕ) (d : Fin t → Fin s), ∃ a : Fin (s ^ t), ∀ v : Fin t, sDigit s a.1 v.1 = (d v).1
  | 0, _ => ⟨⟨0, by simp⟩, fun v ↦ Fin.elim0 v⟩
  | t + 1, d => by
    obtain ⟨a₀, ha₀⟩ := build_sDigit_tuple hs t (fun i ↦ d i.castSucc)
    have hlt : a₀.1 < s ^ (t + 1) :=
      lt_of_lt_of_le a₀.2 (Nat.pow_le_pow_right hs (Nat.le_succ t))
    refine ⟨finReplaceDigit ⟨a₀.1, hlt⟩ (Fin.last t) (d (Fin.last t)), fun v ↦ ?_⟩
    rcases Fin.eq_castSucc_or_eq_last v with ⟨i, rfl⟩ | rfl
    · rw [sDigit_finReplaceDigit_ne _ _ (Fin.val_ne_of_ne (Fin.ne_of_lt i.castSucc_lt_last))]
      exact ha₀ i
    · exact sDigit_finReplaceDigit_self _ _ _

/-- There exists at least one chunk index `a ∈ code1ChunkIndices k r s j` attaining minimum
column-set cardinality `(code1AccessColSet k r s j Jset a).card = r`. -/
theorem exists_card_code1AccessColSet_eq {k r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r)
    {j : Fin (k + r)} {Jset : Finset (Fin (k + r))} (hJsub : Jset ⊆ code1OtherNodes k r s j)
    (hJcard : Jset.card = r - s) :
    ∃ a ∈ code1ChunkIndices k r s j, (code1AccessColSet k r s j Jset a).card = r := by
  classical
  let d : Fin (code1Exponent k r s) → Fin s := fun v' ↦
    if v'.1 = j.1 / s then ⟨j.1 % s, Nat.mod_lt j.1 hs⟩
    else if h : ∃ w : Fin s, v'.1 * s + w.1 ∉ Jset.image Fin.val then Classical.choose h
    else ⟨0, hs⟩
  obtain ⟨a₀, ha₀⟩ := build_sDigit_tuple hs (code1Exponent k r s) d
  let a : Fin (code1GridLen k r s) := a₀
  have haj : a ∈ code1ChunkIndices k r s j := by
    rw [mem_code1ChunkIndices]
    simpa [a, d] using ha₀ ⟨j.1 / s, div_lt_code1Exponent hs j.2⟩
  refine ⟨a, haj, le_antisymm ?_ (card_code1AccessColSet_ge hs hsr hJsub hJcard a)⟩
  refine (Finset.card_le_card fun x hx ↦ ?_).trans (card_base_access_set hs hsr hJsub hJcard).le
  rw [code1AccessColSet_def, Finset.mem_union] at hx
  rcases hx with hxj | hxq
  · exact Finset.mem_union_left _ hxj
  · obtain ⟨q, hqJ, hxq⟩ := Finset.mem_biUnion.mp hxq
    refine Finset.mem_union_right _ ?_
    split_ifs at hxq with hdig
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hxq
      let qv : Fin (code1Exponent k r s) := ⟨q.1 / s, div_lt_code1Exponent hs q.2⟩
      have hqv_ne : qv.1 ≠ j.1 / s := div_ne_of_mem_code1OtherNodes hs (hJsub hqJ)
      by_cases hex : ∃ w' : Fin s, qv.1 * s + w'.1 ∉ Jset.image Fin.val
      · exfalso
        have hd_eq : d qv = Classical.choose hex := by
          dsimp [d]; rw [ite_eq_right hqv_ne, dite_eq_left hex]
        have hmod : (Classical.choose hex).1 = q.1 % s := by
          rw [← hd_eq, ← ha₀ qv]; exact hdig
        refine Classical.choose_spec hex (Finset.mem_image.mpr ⟨q, hqJ, ?_⟩)
        dsimp [qv] at hmod ⊢
        rw [hmod, mul_comm]; exact (Nat.div_add_mod q.1 s).symm
      · push Not at hex
        exact hex ⟨w, Finset.mem_range.mp hw⟩
    · rw [Finset.mem_singleton] at hxq
      exact hxq ▸ Finset.mem_image_of_mem Fin.val hqJ

private lemma code1AccessColSet_subset_of_mem_same_div {k r s : ℕ} (hs : 1 ≤ s)
    (j : Fin (k + r)) (Jset : Finset (Fin (k + r)))
    {a₁ a₂ : Fin (code1GridLen k r s)} {q : Fin (k + r)} (hqJ : q ∈ Jset)
    (hqdig : sDigit s a₂.1 (q.1 / s) = q.1 % s)
    (hsame : ∀ v' ≠ q.1 / s, sDigit s a₁.1 v' = sDigit s a₂.1 v') :
    code1AccessColSet k r s j Jset a₁ ⊆ code1AccessColSet k r s j Jset a₂ := by
  intro x hx
  rw [code1AccessColSet_def, Finset.mem_union] at hx ⊢
  rcases hx with hxj | hxp
  · exact Or.inl hxj
  · obtain ⟨p, hpJ, hxp⟩ := Finset.mem_biUnion.mp hxp
    refine Or.inr (Finset.mem_biUnion.mpr ?_)
    by_cases hpq : p.1 / s = q.1 / s
    · refine ⟨q, hqJ, ?_⟩
      rw [ite_eq_left hqdig]
      split_ifs at hxp
      · rwa [hpq] at hxp
      · rw [Finset.mem_singleton] at hxp; subst hxp
        refine Finset.mem_image.mpr ⟨p.1 % s, Finset.mem_range.mpr (Nat.mod_lt p.1 hs), ?_⟩
        rw [← hpq, mul_comm]; exact Nat.div_add_mod p.1 s
    · refine ⟨p, hpJ, ?_⟩
      rwa [hsame (p.1 / s) hpq] at hxp

private lemma code1AccessColSet_ssubset_of_notMem {k r s : ℕ} (hs : 1 ≤ s) {j : Fin (k + r)}
    {Jset : Finset (Fin (k + r))} (hJsub : Jset ⊆ code1OtherNodes k r s j)
    {a : Fin (code1GridLen k r s)} {q : Fin (k + r)} (hqJ : q ∈ Jset)
    (hdig : sDigit s a.1 (q.1 / s) = q.1 % s) {w : Fin s}
    (hnot : ∀ q' ∈ Jset, (q.1 / s) * s + w.1 ≠ q'.1) :
    code1AccessColSet k r s j Jset (gridReplace hs a q w) ⊂
      code1AccessColSet k r s j Jset a := by
  refine Finset.ssubset_iff_of_subset
    (code1AccessColSet_subset_of_mem_same_div hs j Jset hqJ hdig fun v' hv' ↦
      gridReplace_sDigit_ne hs a q hv' w) |>.mpr ⟨(q.1 / s) * s + w.1, ?_, ?_⟩
  · rw [code1AccessColSet_def, Finset.mem_union]
    refine Or.inr (Finset.mem_biUnion.mpr ⟨q, hqJ, ?_⟩)
    rw [ite_eq_left hdig]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr w.2)
  · rw [code1AccessColSet_def, Finset.mem_union]
    rintro (hxj | hxp)
    · obtain ⟨w', hw', heq⟩ := Finset.mem_image.mp hxj
      have hdiv : q.1 / s = j.1 / s := by
        have h := congrArg (· / s) heq.symm
        rwa [mul_add_div_eq hs w.2, mul_add_div_eq hs (Finset.mem_range.mp hw')] at h
      exact div_ne_of_mem_code1OtherNodes hs (hJsub hqJ) hdiv
    · obtain ⟨p, hpJ, hxp⟩ := Finset.mem_biUnion.mp hxp
      by_cases hpq : p.1 / s = q.1 / s
      · have hpdig_ne : sDigit s (gridReplace hs a q w).1 (p.1 / s) ≠ p.1 % s := by
          rw [hpq, gridReplace_sDigit_self]
          intro hweq; apply hnot p hpJ
          rw [← hpq, hweq, mul_comm]; exact Nat.div_add_mod p.1 s
        rw [ite_eq_right hpdig_ne, Finset.mem_singleton] at hxp
        exact hnot p hpJ hxp
      · split_ifs at hxp
        · obtain ⟨w', hw', heq⟩ := Finset.mem_image.mp hxp
          have h := congrArg (· / s) heq
          rw [mul_add_div_eq hs (Finset.mem_range.mp hw'), mul_add_div_eq hs w.2] at h
          exact hpq h
        · rw [Finset.mem_singleton] at hxp
          exact hpq ((congrArg (· / s) hxp.symm).trans (mul_add_div_eq hs w.2))

private lemma code1AccessColSet_eq_of_same_div {k r s : ℕ} (hs : 1 ≤ s) (j : Fin (k + r))
    (Jset : Finset (Fin (k + r))) (a : Fin (code1GridLen k r s))
    {q p : Fin (k + r)} (hqJ : q ∈ Jset) (hpJ : p ∈ Jset)
    (hpq : p.1 / s = q.1 / s) (hpdig : sDigit s a.1 (p.1 / s) = p.1 % s) :
    code1AccessColSet k r s j Jset (gridReplace hs a q ⟨q.1 % s, Nat.mod_lt q.1 hs⟩) =
      code1AccessColSet k r s j Jset a := by
  set a' := gridReplace hs a q ⟨q.1 % s, Nat.mod_lt q.1 hs⟩
  have hqdig : sDigit s a'.1 (q.1 / s) = q.1 % s := gridReplace_sDigit_self hs a q _
  refine Finset.Subset.antisymm
    (code1AccessColSet_subset_of_mem_same_div hs j Jset hpJ hpdig fun v' hv' ↦
      gridReplace_sDigit_ne hs a q (fun h ↦ hv' (h.trans hpq.symm)) _)
    (code1AccessColSet_subset_of_mem_same_div hs j Jset hqJ hqdig fun v' hv' ↦
      (gridReplace_sDigit_ne hs a q hv' _).symm)

private def castCol {K k r : ℕ} (hkK : k ≤ K) (p : Fin (k + r)) : Fin (K + r) :=
  ⟨p.1, lt_of_lt_of_le p.2 (Nat.add_le_add_right hkK r)⟩

private lemma castCol_injective {K k r : ℕ} (hkK : k ≤ K) :
    Function.Injective (castCol (K := K) (k := k) (r := r) hkK) :=
  fun _ _ heq ↦ Fin.ext (by simpa [castCol] using congrArg Fin.val heq)

private def offPsi {F : Type*} [Field F] {m : ℕ}
    (Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (w u : ℕ) : Matrix (Fin m) (Fin m) F :=
  if w < u then Ψ₃ else if w = u then 1 else Ψ₄

private def code1NodeRowVec {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hkK : k ≤ K)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code1Subpacket k r s m) → F)
    (i : Fin r) (p : Fin (k + r)) (a : Fin (code1GridLen k r s)) : Fin m → F :=
  if sDigit s a.1 (p.1 / s) = p.1 % s then
    ∑ w : Fin s,
      A i (castCol hkK (code1GroupNode k r s p w)) *ᵥ
        (offPsi Ψ₃ Ψ₄ w.1 (p.1 % s) *ᵥ
          chunk m (code1GridLen k r s) (c p) (gridReplace hs a p w))
  else
    A i (castCol hkK p) *ᵥ
      ((if sDigit s a.1 (p.1 / s) < p.1 % s then Ψ₁ else Ψ₂) *ᵥ
        chunk m (code1GridLen k r s) (c p) a)

private lemma code1NodeRowVec_eq_row_sum {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hkK : k ≤ K)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code1Subpacket k r s m) → F)
    (i : Fin r) (p : Fin (k + r)) (a : Fin (code1GridLen k r s)) :
    code1NodeRowVec hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i p a =
      ∑ b : Fin (code1GridLen k r s),
        code1BlockEntry K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i p a b *ᵥ
          chunk m (code1GridLen k r s) (c p) b := by
  rw [code1NodeRowVec, code1BlockEntry_row_sum hs A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i p a]
  have hp_div : (p.1 / s) * s + p.1 % s = p.1 := by rw [mul_comm]; exact Nat.div_add_mod p.1 s
  have hp_sub : p.1 - p.1 % s = (p.1 / s) * s := by omega
  by_cases ha : sDigit s a.1 (p.1 / s) = p.1 % s
  · rw [ite_eq_left ha, ite_eq_left ha]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hg_eq : gridReplace hs a p w =
        finReplaceDigit a ⟨p.1 / s, div_lt_code1Exponent hs p.2⟩ w := rfl
    rw [hg_eq, code1BlockEntry_replace hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i p a ha w, offPsi]
    rcases lt_trichotomy w.1 (p.1 % s) with hlt | heq | hgt
    · have hcol : castCol hkK (code1GroupNode k r s p w) =
          ⟨p.1 - p.1 % s + w.1, code1_colIdx_lt_of_lt hkK p.2 hlt⟩ := by
        ext; have hlt_kr : (p.1 / s) * s + w.1 < k + r := by have := p.2; omega
        simp [castCol, hp_sub, Nat.mod_eq_of_lt hlt_kr]
      rw [ite_eq_left hlt, dite_eq_left hlt, hcol, Matrix.mulVec_mulVec]
    · have h1 : ¬ w.1 < p.1 % s := by omega
      have hcol : castCol hkK (code1GroupNode k r s p w) =
          ⟨p.1, lt_of_lt_of_le p.2 (Nat.add_le_add_right hkK r)⟩ := by
        ext; have hpeq : (p.1 / s) * s + w.1 = p.1 := by omega
        simp [castCol, hpeq, Nat.mod_eq_of_lt p.2]
      rw [ite_eq_right h1, ite_eq_left heq, dite_eq_right h1, ite_eq_left heq, hcol,
        Matrix.one_mulVec]
    · have h1 : ¬ w.1 < p.1 % s := by omega
      have h2 : w.1 ≠ p.1 % s := by omega
      have hcol : castCol hkK (code1GroupNode k r s p w) =
          ⟨(p.1 - p.1 % s + w.1) % (k + r), code1_colIdx_mod_lt hkK p.2⟩ := by
        ext; simp [castCol, hp_sub]
      rw [ite_eq_right h1, ite_eq_right h2, dite_eq_right h1, ite_eq_right h2, hcol,
        Matrix.mulVec_mulVec]
  · rw [ite_eq_right ha, ite_eq_right ha]
    by_cases hlt : sDigit s a.1 (p.1 / s) < p.1 % s
    · rw [ite_eq_left hlt, code1BlockEntry_diag_lt hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i p a hlt,
        Matrix.mulVec_mulVec]; rfl
    · have hgt : p.1 % s < sDigit s a.1 (p.1 / s) := by omega
      rw [ite_eq_right hlt, code1BlockEntry_diag_gt hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i p a hgt,
        Matrix.mulVec_mulVec]; rfl

private lemma code1NodeRowVec_eq_zero_of_helper {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hkK : k ≤ K)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    {c : Fin (k + r) → Fin (code1Subpacket k r s m) → F}
    {j t : Fin (k + r)} (htj : t ≠ j)
    (ht_zero : ∀ b ∈ code1ChunkIndices k r s j, chunk m (code1GridLen k r s) (c t) b = 0)
    (i : Fin r) {a : Fin (code1GridLen k r s)} (ha : a ∈ code1ChunkIndices k r s j) :
    code1NodeRowVec hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i t a = 0 := by
  have hadig : sDigit s a.1 (j.1 / s) = j.1 % s := mem_code1ChunkIndices.mp ha
  rw [code1NodeRowVec]
  by_cases hdiv : t.1 / s = j.1 / s
  · have htdig_ne : sDigit s a.1 (t.1 / s) ≠ t.1 % s := by
      rw [hdiv, hadig]
      exact fun hmod ↦ htj (fin_eq_of_div_mod_eq hdiv hmod.symm)
    rw [ite_eq_right htdig_ne, ht_zero a ha, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · by_cases htdig : sDigit s a.1 (t.1 / s) = t.1 % s
    · rw [ite_eq_left htdig]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hw_mem : gridReplace hs a t w ∈ code1ChunkIndices k r s j := by
        rw [mem_code1ChunkIndices]
        exact (gridReplace_sDigit_ne hs a t (Ne.symm hdiv) w).trans hadig
      rw [ht_zero _ hw_mem, Matrix.mulVec_zero, Matrix.mulVec_zero]
    · rw [ite_eq_right htdig, ht_zero a ha, Matrix.mulVec_zero, Matrix.mulVec_zero]

private lemma sum_univ_eq_j_add_helpers_add_sdiff {M : Type*} [AddCommMonoid M] {k r s : ℕ}
    (hs : 1 ≤ s) {j : Fin (k + r)} {G : Finset (Fin (k + r))}
    (hGsub : G ⊆ code1OtherNodes k r s j) (f : Fin (k + r) → M) :
    (∑ p : Fin (k + r), f p) =
      f j + (∑ t ∈ code1HelperFinset k r s j G, f t) +
        ∑ q ∈ code1OtherNodes k r s j \ G, f q := by
  set H := code1HelperFinset k r s j G
  set Jset := code1OtherNodes k r s j \ G
  have hdisj_jH : Disjoint ({j} : Finset (Fin (k + r))) H :=
    Finset.disjoint_singleton_left.mpr (notMem_code1HelperFinset_self hs hGsub)
  have hdisj_jHJ : Disjoint ({j} ∪ H) Jset := by
    rw [Finset.disjoint_left]
    intro p hp1 hpJ
    obtain ⟨hpOther, hpNotG⟩ := Finset.mem_sdiff.mp hpJ
    rcases Finset.mem_union.mp hp1 with hpj | hpH
    · exact (mem_code1OtherNodes.mp hpOther)
        (Finset.mem_singleton.mp hpj ▸ mem_code1GroupNodes_self hs j)
    · rcases mem_code1HelperFinset.mp hpH with hpG | hpE
      · exact hpNotG hpG
      · exact (mem_code1OtherNodes.mp hpOther) (Finset.mem_of_mem_erase hpE)
  have huniv : ({j} ∪ H) ∪ Jset = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true]
    by_cases hpG_grp : p ∈ code1GroupNodes k r s j
    · by_cases hpj : p = j
      · exact Or.inl (Or.inl hpj)
      · exact Or.inl (Or.inr (mem_code1HelperFinset.mpr
          (Or.inr (Finset.mem_erase.mpr ⟨hpj, hpG_grp⟩))))
    · by_cases hpG : p ∈ G
      · exact Or.inl (Or.inr (mem_code1HelperFinset.mpr (Or.inl hpG)))
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨mem_code1OtherNodes.mpr hpG_grp, hpG⟩)
  rw [← huniv, Finset.sum_union hdisj_jHJ, Finset.sum_union hdisj_jH, Finset.sum_singleton]

private def code1AggregatedVec {F : Type*} [Field F] {k r s m : ℕ} (hs : 1 ≤ s)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code1Subpacket k r s m) → F)
    (Jset : Finset (Fin (k + r))) (a : Fin (code1GridLen k r s))
    (q : Fin (k + r)) : Fin m → F :=
  (if sDigit s a.1 (q.1 / s) = q.1 % s then 0
   else (if sDigit s a.1 (q.1 / s) < q.1 % s then Ψ₁ else Ψ₂) *ᵥ
     chunk m (code1GridLen k r s) (c q) a) +
  ∑ p ∈ Jset,
    if sDigit s a.1 (p.1 / s) = p.1 % s ∧ p.1 / s = q.1 / s then
      offPsi Ψ₃ Ψ₄ (q.1 % s) (p.1 % s) *ᵥ
        chunk m (code1GridLen k r s) (c p) (gridReplace hs a p ⟨q.1 % s, Nat.mod_lt q.1 hs⟩)
    else 0

private lemma sum_nonhelpers_eq_aggregated {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hkK : k ≤ K)
    (A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (c : Fin (k + r) → Fin (code1Subpacket k r s m) → F)
    (Jset : Finset (Fin (k + r))) (a : Fin (code1GridLen k r s))
    (hoff : ∀ p ∈ Jset, sDigit s a.1 (p.1 / s) = p.1 % s → ∀ w : Fin s,
      (∀ q' ∈ Jset, (p.1 / s) * s + w.1 ≠ q'.1) →
      chunk m (code1GridLen k r s) (c p) (gridReplace hs a p w) = 0)
    (i : Fin r) :
    (∑ p ∈ Jset, code1NodeRowVec hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i p a) =
      ∑ q ∈ Jset, A i (castCol hkK q) *ᵥ
        code1AggregatedVec hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a q := by
  let diagV : Fin (k + r) → Fin m → F := fun q ↦
    (if sDigit s a.1 (q.1 / s) < q.1 % s then Ψ₁ else Ψ₂) *ᵥ
      chunk m (code1GridLen k r s) (c q) a
  let offV : Fin (k + r) → Fin (k + r) → Fin m → F := fun p q ↦
    offPsi Ψ₃ Ψ₄ (q.1 % s) (p.1 % s) *ᵥ
      chunk m (code1GridLen k r s) (c p) (gridReplace hs a p ⟨q.1 % s, Nat.mod_lt q.1 hs⟩)
  have hp_rewrite : ∀ p ∈ Jset,
      code1NodeRowVec hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i p a =
        ∑ q ∈ Jset,
          ((if p = q ∧ sDigit s a.1 (q.1 / s) ≠ q.1 % s then
              A i (castCol hkK q) *ᵥ diagV q else 0) +
           (if sDigit s a.1 (p.1 / s) = p.1 % s ∧ p.1 / s = q.1 / s then
              A i (castCol hkK q) *ᵥ offV p q else 0)) := by
    intro p hpJ
    rw [Finset.sum_add_distrib, code1NodeRowVec]
    by_cases hpdig : sDigit s a.1 (p.1 / s) = p.1 % s
    · rw [ite_eq_left hpdig]
      have hdiag0 :
          (∑ q ∈ Jset, if p = q ∧ sDigit s a.1 (q.1 / s) ≠ q.1 % s then
            A i (castCol hkK q) *ᵥ diagV q else 0) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun h ↦ h.2 (h.1 ▸ hpdig)
      rw [hdiag0, zero_add]
      let g : Fin s → Fin m → F := fun w ↦
        A i (castCol hkK (code1GroupNode k r s p w)) *ᵥ
          (offPsi Ψ₃ Ψ₄ w.1 (p.1 % s) *ᵥ
            chunk m (code1GridLen k r s) (c p) (gridReplace hs a p w))
      have hw_split : ∀ w : Fin s,
          g w = ∑ q ∈ Jset, if p.1 / s = q.1 / s ∧ w.1 = q.1 % s then g w else 0 := by
        intro w
        by_cases hex : ∃ q ∈ Jset, p.1 / s = q.1 / s ∧ w.1 = q.1 % s
        · obtain ⟨q₀, hq₀J, hdiv₀, hmod₀⟩ := hex
          have hcond : p.1 / s = q₀.1 / s ∧ w.1 = q₀.1 % s := ⟨hdiv₀, hmod₀⟩
          symm
          rw [Finset.sum_eq_single q₀
            (fun q _ hqne ↦ ite_eq_right
              (fun h : p.1 / s = q.1 / s ∧ w.1 = q.1 % s ↦
                hqne (fin_eq_of_div_mod_eq (h.1.symm.trans hdiv₀) (h.2.symm.trans hmod₀))))
            (fun hnot ↦ absurd hq₀J hnot), ite_eq_left hcond]
        · push Not at hex
          have hnot_eq : ∀ q' ∈ Jset, (p.1 / s) * s + w.1 ≠ q'.1 := by
            intro q' hq'J heq
            have hd : q'.1 / s = p.1 / s := heq ▸ mul_add_div_eq hs w.2
            have hm : q'.1 % s = w.1 := by
              rw [← heq, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w.2]
            exact hex q' hq'J hd.symm hm.symm
          have hg0 : g w = 0 := by
            dsimp [g]; rw [hoff p hpJ hpdig w hnot_eq, Matrix.mulVec_zero, Matrix.mulVec_zero]
          rw [hg0]
          exact (Finset.sum_eq_zero fun q hqJ ↦ ite_eq_right
            (fun h : p.1 / s = q.1 / s ∧ w.1 = q.1 % s ↦ hex q hqJ h.1 h.2)).symm
      change (∑ w : Fin s, g w) = _
      rw [Finset.sum_congr rfl fun w _ ↦ hw_split w, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hpq : p.1 / s = q.1 / s
      · rw [ite_eq_left ⟨hpdig, hpq⟩]
        let w₀ : Fin s := ⟨q.1 % s, Nat.mod_lt q.1 hs⟩
        have hcond₀ : p.1 / s = q.1 / s ∧ w₀.1 = q.1 % s := ⟨hpq, rfl⟩
        rw [Finset.sum_eq_single w₀
          (fun w _ hwne ↦ ite_eq_right
            (fun h : p.1 / s = q.1 / s ∧ w.1 = q.1 % s ↦ hwne (Fin.ext h.2)))
          (fun hnot ↦ absurd (Finset.mem_univ w₀) hnot), ite_eq_left hcond₀]
        have hnode : code1GroupNode k r s p w₀ = q := Fin.ext (by
          rw [code1GroupNode_val]
          have hq_eq : (p.1 / s) * s + w₀.1 = q.1 := by
            dsimp [w₀]; rw [hpq, mul_comm]; exact Nat.div_add_mod q.1 s
          rw [hq_eq, Nat.mod_eq_of_lt q.2])
        dsimp [g, offV, w₀]; rw [hnode]
      · rw [ite_eq_right (fun h : sDigit s a.1 (p.1 / s) = p.1 % s ∧ p.1 / s = q.1 / s ↦ hpq h.2)]
        exact Finset.sum_eq_zero fun w _ ↦
          ite_eq_right (fun h : p.1 / s = q.1 / s ∧ w.1 = q.1 % s ↦ hpq h.1)
    · rw [ite_eq_right hpdig]
      have hoff0 :
          (∑ q ∈ Jset, if sDigit s a.1 (p.1 / s) = p.1 % s ∧ p.1 / s = q.1 / s then
            A i (castCol hkK q) *ᵥ offV p q else 0) = 0 :=
        Finset.sum_eq_zero fun q _ ↦
          ite_eq_right (fun h : sDigit s a.1 (p.1 / s) = p.1 % s ∧ p.1 / s = q.1 / s ↦ hpdig h.1)
      rw [hoff0, add_zero]
      have hcond_p : p = p ∧ sDigit s a.1 (p.1 / s) ≠ p.1 % s := ⟨rfl, hpdig⟩
      symm
      rw [Finset.sum_eq_single p
        (fun q _ hqp ↦ ite_eq_right
          (fun h : p = q ∧ sDigit s a.1 (q.1 / s) ≠ q.1 % s ↦ hqp h.1.symm))
        (fun hnot ↦ absurd hpJ hnot), ite_eq_left hcond_p]
  rw [Finset.sum_congr rfl hp_rewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hqJ ↦ ?_
  rw [Finset.sum_add_distrib, code1AggregatedVec, Matrix.mulVec_add, Matrix.mulVec_sum]
  congr 1
  · by_cases hqdig : sDigit s a.1 (q.1 / s) = q.1 % s
    · rw [ite_eq_left hqdig, Matrix.mulVec_zero]
      exact Finset.sum_eq_zero fun p _ ↦
        ite_eq_right (fun h : p = q ∧ sDigit s a.1 (q.1 / s) ≠ q.1 % s ↦ h.2 hqdig)
    · rw [ite_eq_right hqdig, Finset.sum_eq_single q
        (fun p _ hpq ↦ ite_eq_right
          (fun h : p = q ∧ sDigit s a.1 (q.1 / s) ≠ q.1 % s ↦ hpq h.1))
        (fun hnot ↦ absurd hqJ hnot), ite_eq_left ⟨rfl, hqdig⟩]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : sDigit s a.1 (p.1 / s) = p.1 % s ∧ p.1 / s = q.1 / s
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, Matrix.mulVec_zero]

private lemma code1_mds_step_at_row {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hkK : k ≤ K)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    {c : Fin (k + r) → Fin (code1Subpacket k r s m) → F}
    {j : Fin (k + r)} {Jset : Finset (Fin (k + r))}
    (hJsub : Jset ⊆ code1OtherNodes k r s j) (hJcard : Jset.card = r - s)
    {a : Fin (code1GridLen k r s)} (ha : a ∈ code1ChunkIndices k r s j)
    (hrow : ∀ i : Fin r,
      code1NodeRowVec hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i j a +
        ∑ q ∈ Jset, code1NodeRowVec hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i q a = 0)
    (hoff : ∀ p ∈ Jset, sDigit s a.1 (p.1 / s) = p.1 % s → ∀ w : Fin s,
      (∀ q' ∈ Jset, (p.1 / s) * s + w.1 ≠ q'.1) →
      chunk m (code1GridLen k r s) (c p) (gridReplace hs a p w) = 0) :
    (∀ w : Fin s, chunk m (code1GridLen k r s) (c j) (gridReplace hs a j w) = 0) ∧
    (∀ q ∈ Jset, code1AggregatedVec hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a q = 0) := by
  have hadig : sDigit s a.1 (j.1 / s) = j.1 % s := mem_code1ChunkIndices.mp ha
  have hcard_sum : Fintype.card (Fin s ⊕ Jset) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hJcard]; omega
  let eIdx : Fin r ≃ Fin s ⊕ Jset := (Fintype.equivFinOfCardEq hcard_sum).symm
  let col0 : Fin s ⊕ Jset → Fin (K + r) :=
    Sum.elim (fun w ↦ castCol hkK (code1GroupNode k r s j w)) (fun q ↦ castCol hkK q.1)
  have hcol0_inj : Function.Injective col0 := by
    rintro (w₁ | q₁) (w₂ | q₂) heq
    · exact congrArg Sum.inl (code1GroupNode_injective hsr j (castCol_injective hkK heq))
    · exact absurd (mem_code1GroupNodes.mpr ⟨w₁, castCol_injective hkK heq⟩)
        (mem_code1OtherNodes.mp (hJsub q₂.2))
    · exact absurd (mem_code1GroupNodes.mpr ⟨w₂, (castCol_injective hkK heq).symm⟩)
        (mem_code1OtherNodes.mp (hJsub q₁.2))
    · exact congrArg Sum.inr (Subtype.ext (castCol_injective hkK heq))
  let jVec : Fin s → Fin m → F := fun w ↦
    offPsi Ψ₃ Ψ₄ w.1 (j.1 % s) *ᵥ chunk m (code1GridLen k r s) (c j) (gridReplace hs a j w)
  let y0 : Fin s ⊕ Jset → Fin m → F :=
    Sum.elim jVec (fun q ↦ code1AggregatedVec hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a q.1)
  have hsum0 : ∀ i : Fin r, ∑ idx : Fin r, A i (col0 (eIdx idx)) *ᵥ y0 (eIdx idx) = 0 := by
    intro i
    rw [Fintype.sum_equiv eIdx _ (fun z ↦ A i (col0 z) *ᵥ y0 z) (fun _ ↦ rfl),
      Fintype.sum_sum_type]
    change (∑ w : Fin s, A i (castCol hkK (code1GroupNode k r s j w)) *ᵥ jVec w) +
      (∑ q : Jset, A i (castCol hkK q.1) *ᵥ
        code1AggregatedVec hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a q.1) = 0
    have hj_term :
        (∑ w : Fin s, A i (castCol hkK (code1GroupNode k r s j w)) *ᵥ jVec w) =
          code1NodeRowVec hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i j a := by
      rw [code1NodeRowVec, ite_eq_left hadig]
    have hJ_term :
        (∑ q : Jset,
          A i (castCol hkK q.1) *ᵥ code1AggregatedVec hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a q.1) =
          ∑ q ∈ Jset, code1NodeRowVec hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i q a := by
      rw [Finset.sum_coe_sort Jset (fun q ↦ A i (castCol hkK q) *ᵥ
        code1AggregatedVec hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a q),
        ← sum_nonhelpers_eq_aggregated hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a hoff i]
    rw [hj_term, hJ_term]
    exact hrow i
  have hy_zero := baseCode_eq_zero_of_indexed_sum_mulVec_eq_zero hA
    (hcol0_inj.comp eIdx.injective) hsum0
  have hy0_zero : ∀ z : Fin s ⊕ Jset, y0 z = 0 := fun z ↦ by simpa using hy_zero (eIdx.symm z)
  have hcard_m : Fintype.card (Fin m) = m := Fintype.card_fin m
  refine ⟨fun w ↦ ?_, fun q hqJ ↦ hy0_zero (Sum.inr ⟨q, hqJ⟩)⟩
  have hjw : jVec w = 0 := hy0_zero (Sum.inl w)
  dsimp [jVec, offPsi] at hjw
  rcases lt_trichotomy w.1 (j.1 % s) with hlt | heq | hgt
  · rw [ite_eq_left hlt] at hjw
    exact mulVec_eq_zero_of_rank_eq (hΨ₃.trans hcard_m.symm) hjw
  · have h1 : ¬ w.1 < j.1 % s := by omega
    rwa [ite_eq_right h1, ite_eq_left heq, Matrix.one_mulVec] at hjw
  · have h1 : ¬ w.1 < j.1 % s := by omega
    have h2 : w.1 ≠ j.1 % s := by omega
    rw [ite_eq_right h1, ite_eq_right h2] at hjw
    exact mulVec_eq_zero_of_rank_eq (hΨ₄.trans hcard_m.symm) hjw

private lemma eq_zero_of_aggregated_eq_zero {F : Type*} [Field F] {k r s m : ℕ}
    (hs : 1 ≤ s)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    {c : Fin (k + r) → Fin (code1Subpacket k r s m) → F}
    {j : Fin (k + r)} {Jset : Finset (Fin (k + r))}
    (hJsub : Jset ⊆ code1OtherNodes k r s j)
    {a : Fin (code1GridLen k r s)} (ha : a ∈ code1ChunkIndices k r s j)
    (hagg_a : ∀ q ∈ Jset, code1AggregatedVec hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a q = 0)
    (hagg_same : ∀ a' ∈ code1ChunkIndices k r s j,
      code1AccessColSet k r s j Jset a' = code1AccessColSet k r s j Jset a →
      ∀ q' ∈ Jset, code1AggregatedVec hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a' q' = 0) :
    ∀ q ∈ Jset, chunk m (code1GridLen k r s) (c q) a = 0 := by
  have hcard_m : Fintype.card (Fin m) = m := Fintype.card_fin m
  intro q hqJ
  have hbq := hagg_a q hqJ
  rw [code1AggregatedVec] at hbq
  by_cases hqdig : sDigit s a.1 (q.1 / s) = q.1 % s
  · rw [ite_eq_left hqdig, zero_add, Finset.sum_eq_single q
      (fun p _ hpq ↦ ite_eq_right
        (fun h : sDigit s a.1 (p.1 / s) = p.1 % s ∧ p.1 / s = q.1 / s ↦
          hpq (fin_eq_of_div_mod_eq h.2 (h.1.symm.trans (h.2 ▸ hqdig)))))
      (fun hnot ↦ absurd hqJ hnot), ite_eq_left ⟨hqdig, rfl⟩] at hbq
    dsimp [offPsi] at hbq
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, Matrix.one_mulVec] at hbq
    have hself : gridReplace hs a q ⟨q.1 % s, Nat.mod_lt q.1 hs⟩ = a :=
      Fin.ext (by
        change replaceDigit s a.1 (q.1 / s) (q.1 % s) = a.1
        rw [← hqdig, replaceDigit_self])
    rwa [hself] at hbq
  · rw [ite_eq_right hqdig] at hbq
    by_cases hex : ∃ p ∈ Jset, p.1 / s = q.1 / s ∧ p.1 % s = sDigit s a.1 (q.1 / s)
    · obtain ⟨p, hpJ, hpq_div, hp_mod⟩ := hex
      have hpdig : sDigit s a.1 (p.1 / s) = p.1 % s := by rw [hpq_div, hp_mod]
      set a_q : Fin (code1GridLen k r s) := gridReplace hs a q ⟨q.1 % s, Nat.mod_lt q.1 hs⟩
      have hrep_eq : gridReplace hs a p ⟨q.1 % s, Nat.mod_lt q.1 hs⟩ = a_q :=
        Fin.ext (by simp [a_q, gridReplace, hpq_div])
      have hsum_p :
          (∑ p' ∈ Jset, if sDigit s a.1 (p'.1 / s) = p'.1 % s ∧ p'.1 / s = q.1 / s then
            offPsi Ψ₃ Ψ₄ (q.1 % s) (p'.1 % s) *ᵥ
              chunk m (code1GridLen k r s) (c p') (gridReplace hs a p' ⟨q.1 % s, Nat.mod_lt q.1 hs⟩)
          else 0) =
            offPsi Ψ₃ Ψ₄ (q.1 % s) (p.1 % s) *ᵥ chunk m (code1GridLen k r s) (c p) a_q := by
        rw [Finset.sum_eq_single p
          (fun p' _ hp'p ↦ ite_eq_right
            (fun h : sDigit s a.1 (p'.1 / s) = p'.1 % s ∧ p'.1 / s = q.1 / s ↦
              hp'p (fin_eq_of_div_mod_eq (h.2.trans hpq_div.symm)
                (h.1.symm.trans (h.2 ▸ hp_mod.symm)))))
          (fun hnot ↦ absurd hpJ hnot), ite_eq_left ⟨hpdig, hpq_div⟩, hrep_eq]
      rw [hsum_p] at hbq
      have ha_q_mem : a_q ∈ code1ChunkIndices k r s j := by
        rw [mem_code1ChunkIndices]
        have hqv_ne : q.1 / s ≠ j.1 / s := div_ne_of_mem_code1OtherNodes hs (hJsub hqJ)
        exact (gridReplace_sDigit_ne hs a q hqv_ne.symm _).trans (mem_code1ChunkIndices.mp ha)
      have ha_q_col : code1AccessColSet k r s j Jset a_q = code1AccessColSet k r s j Jset a :=
        code1AccessColSet_eq_of_same_div hs j Jset a hqJ hpJ hpq_div hpdig
      have hbp := hagg_same a_q ha_q_mem ha_q_col p hpJ
      rw [code1AggregatedVec] at hbp
      have ha_q_qdig : sDigit s a_q.1 (q.1 / s) = q.1 % s := gridReplace_sDigit_self hs a q _
      have ha_q_pdig : sDigit s a_q.1 (p.1 / s) = q.1 % s := hpq_div ▸ ha_q_qdig
      have hp_mod_ne_q : p.1 % s ≠ q.1 % s := hp_mod.trans_ne hqdig
      have ha_q_pne : sDigit s a_q.1 (p.1 / s) ≠ p.1 % s := ha_q_pdig ▸ hp_mod_ne_q.symm
      have hrep_back : gridReplace hs a_q q ⟨p.1 % s, Nat.mod_lt p.1 hs⟩ = a :=
        Fin.ext (by
          change replaceDigit s (replaceDigit s a.1 (q.1 / s) (q.1 % s)) (q.1 / s) (p.1 % s) = a.1
          rw [replaceDigit_idem (Nat.mod_lt q.1 hs), hp_mod, replaceDigit_self])
      have hsum_q :
          (∑ p' ∈ Jset, if sDigit s a_q.1 (p'.1 / s) = p'.1 % s ∧ p'.1 / s = p.1 / s then
            offPsi Ψ₃ Ψ₄ (p.1 % s) (p'.1 % s) *ᵥ
              chunk m (code1GridLen k r s) (c p')
                (gridReplace hs a_q p' ⟨p.1 % s, Nat.mod_lt p.1 hs⟩)
          else 0) =
            offPsi Ψ₃ Ψ₄ (p.1 % s) (q.1 % s) *ᵥ chunk m (code1GridLen k r s) (c q) a := by
        rw [Finset.sum_eq_single q
          (fun p' _ hp'q ↦ ite_eq_right
            (fun h : sDigit s a_q.1 (p'.1 / s) = p'.1 % s ∧ p'.1 / s = p.1 / s ↦
              hp'q (fin_eq_of_div_mod_eq (h.2.trans hpq_div)
                (h.1.symm.trans ((h.2.trans hpq_div) ▸ ha_q_qdig)))))
          (fun hnot ↦ absurd hqJ hnot), ite_eq_left ⟨ha_q_qdig, hpq_div.symm⟩, hrep_back]
      rw [ite_eq_right ha_q_pne, hsum_q] at hbp
      dsimp [offPsi] at hbq hbp
      by_cases hlt : sDigit s a.1 (q.1 / s) < q.1 % s
      · have hp_lt_q : p.1 % s < q.1 % s := hp_mod.trans_lt hlt
        have hnot_q_lt_p : ¬ q.1 % s < p.1 % s := by omega
        have hnot_a_q_lt : ¬ sDigit s a_q.1 (p.1 / s) < p.1 % s := by rw [ha_q_pdig]; omega
        simp only [hlt, hnot_q_lt_p, hp_mod_ne_q.symm, ↓reduceIte] at hbq
        simp only [hnot_a_q_lt, hp_lt_q, ↓reduceIte, add_comm] at hbp
        exact (eq_zero_of_psiPair_mulVec hΨpair hbq hbp).1
      · have hq_lt_p : q.1 % s < p.1 % s := by omega
        have hnot_p_lt_q : ¬ p.1 % s < q.1 % s := by omega
        have ha_q_lt : sDigit s a_q.1 (p.1 / s) < p.1 % s := ha_q_pdig.symm ▸ hq_lt_p
        simp only [hlt, hq_lt_p, ↓reduceIte] at hbq
        simp only [ha_q_lt, hnot_p_lt_q, hp_mod_ne_q, ↓reduceIte, add_comm] at hbp
        exact (eq_zero_of_psiPair_mulVec_swap hΨpair hbq hbp).1
    · push Not at hex
      have hsum0 :
          (∑ p ∈ Jset, if sDigit s a.1 (p.1 / s) = p.1 % s ∧ p.1 / s = q.1 / s then
            offPsi Ψ₃ Ψ₄ (q.1 % s) (p.1 % s) *ᵥ
              chunk m (code1GridLen k r s) (c p)
                (gridReplace hs a p ⟨q.1 % s, Nat.mod_lt q.1 hs⟩)
          else 0) = 0 :=
        Finset.sum_eq_zero fun p hpJ ↦ ite_eq_right
          (fun h : sDigit s a.1 (p.1 / s) = p.1 % s ∧ p.1 / s = q.1 / s ↦
            hex p hpJ h.2 (h.1.symm.trans (by rw [h.2])))
      rw [hsum0, add_zero] at hbq
      by_cases hlt : sDigit s a.1 (q.1 / s) < q.1 % s
      · rw [ite_eq_left hlt] at hbq
        exact mulVec_eq_zero_of_rank_eq (hΨ₁.trans hcard_m.symm) hbq
      · rw [ite_eq_right hlt] at hbq
        exact mulVec_eq_zero_of_rank_eq (hΨ₂.trans hcard_m.symm) hbq

/-- Linear direct-access repair of any failed node `j` of Generic Construction 1 from any helper
set `code1HelperFinset k r s j G` where `G ⊆ code1OtherNodes k r s j` has cardinality `k`. -/
theorem code1_hasLinearDirectAccessRepair {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hkK : k ≤ K)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    (j : Fin (k + r)) {G : Finset (Fin (k + r))}
    (hGsub : G ⊆ code1OtherNodes k r s j) (hGcard : G.card = k) :
    HasLinearDirectAccessRepair (code1 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) j
      (↑(code1HelperFinset k r s j G) : Set (Fin (k + r)))
      (fun _ ↦ code1AccessedCoords k r s m j) := by
  set D : Set (Fin (k + r)) := ↑(code1HelperFinset k r s j G)
  have hjD : j ∉ D := notMem_code1HelperFinset_self hs hGsub
  refine hasLinearDirectAccessRepair_of_eq_zero _ j D hjD _ fun c hc hobs ↦ ?_
  set Jset : Finset (Fin (k + r)) := code1OtherNodes k r s j \ G
  have hJsub : Jset ⊆ code1OtherNodes k r s j := Finset.sdiff_subset
  have hJcard : Jset.card = r - s := by
    rw [Finset.card_sdiff_of_subset hGsub, card_code1OtherNodes hsr j, hGcard]; omega
  have hhelper_chunks : ∀ t ∈ code1HelperFinset k r s j G, ∀ b ∈ code1ChunkIndices k r s j,
      chunk m (code1GridLen k r s) (c t) b = 0 := by
    intro t ht b hb
    ext p
    have hx_mem : (eBlock m (code1GridLen k r s) (b, p) : Fin (code1Subpacket k r s m)) ∈
        code1AccessedCoords k r s m j :=
      (eBlock_mem_code1AccessedCoords b p).mpr (mem_code1ChunkIndices.mp hb)
    exact (chunk_apply m (code1GridLen k r s) (c t) b p).trans
      (hobs ⟨t, ht⟩ ⟨eBlock m (code1GridLen k r s) (b, p), hx_mem⟩)
  have hrow_eq : ∀ a ∈ code1ChunkIndices k r s j, ∀ i : Fin r,
      code1NodeRowVec hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i j a +
        ∑ q ∈ Jset, code1NodeRowVec hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i q a = 0 := by
    intro a ha i
    have htotal : (∑ p : Fin (k + r), code1NodeRowVec hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i p a) = 0 := by
      simp_rw [code1NodeRowVec_eq_row_sum]
      exact (mem_code1_iff A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c).mp hc i a
    rw [sum_univ_eq_j_add_helpers_add_sdiff hs hGsub] at htotal
    have hH0 :
        (∑ t ∈ code1HelperFinset k r s j G,
          code1NodeRowVec hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c i t a) = 0 :=
      Finset.sum_eq_zero fun t ht ↦
        code1NodeRowVec_eq_zero_of_helper hs hkK A Ψ₁ Ψ₂ Ψ₃ Ψ₄
          (by rintro rfl; exact hjD ht) (hhelper_chunks t ht) i ha
    rwa [hH0, add_zero] at htotal
  have hind : ∀ (n : ℕ) (a : Fin (code1GridLen k r s)),
      a ∈ code1ChunkIndices k r s j →
      (code1AccessColSet k r s j Jset a).card = n →
      (∀ w : Fin s, chunk m (code1GridLen k r s) (c j) (gridReplace hs a j w) = 0) ∧
      (∀ q ∈ Jset, chunk m (code1GridLen k r s) (c q) a = 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hmds_n : ∀ a' ∈ code1ChunkIndices k r s j,
          (code1AccessColSet k r s j Jset a').card = n →
          (∀ w : Fin s, chunk m (code1GridLen k r s) (c j) (gridReplace hs a' j w) = 0) ∧
          (∀ q ∈ Jset, code1AggregatedVec hs Ψ₁ Ψ₂ Ψ₃ Ψ₄ c Jset a' q = 0) := by
        intro a' ha' hcard'
        refine code1_mds_step_at_row hs hsr hkK hA hΨ₃ hΨ₄ hJsub hJcard ha' (hrow_eq a' ha')
          fun p hpJ hpdig w hnot ↦ ?_
        set a'' := gridReplace hs a' p w
        have ha''_mem : a'' ∈ code1ChunkIndices k r s j := by
          rw [mem_code1ChunkIndices]
          have hpv_ne : p.1 / s ≠ j.1 / s := div_ne_of_mem_code1OtherNodes hs (hJsub hpJ)
          exact (gridReplace_sDigit_ne hs a' p hpv_ne.symm w).trans (mem_code1ChunkIndices.mp ha')
        have hlt_card : (code1AccessColSet k r s j Jset a'').card < n :=
          hcard' ▸ Finset.card_lt_card
            (code1AccessColSet_ssubset_of_notMem hs hJsub hpJ hpdig hnot)
        exact (ih _ hlt_card a'' ha''_mem rfl).2 p hpJ
      intro a ha hcard
      refine ⟨(hmds_n a ha hcard).1,
        eq_zero_of_aggregated_eq_zero hs hΨ₁ hΨ₂ hΨpair hJsub ha (hmds_n a ha hcard).2
          fun a' ha' hcol_eq ↦ (hmds_n a' ha' (hcol_eq.symm ▸ hcard)).2⟩
  ext x
  set bp := (eBlock m (code1GridLen k r s)).symm x
  set a : Fin (code1GridLen k r s) := gridReplace hs bp.1 j ⟨j.1 % s, Nat.mod_lt j.1 hs⟩
  have ha_mem : a ∈ code1ChunkIndices k r s j := by
    rw [mem_code1ChunkIndices]
    exact gridReplace_sDigit_self hs bp.1 j _
  have hb_eq : gridReplace hs a j ⟨sDigit s bp.1.1 (j.1 / s), sDigit_lt hs⟩ = bp.1 :=
    Fin.ext (by
      change replaceDigit s (replaceDigit s bp.1.1 (j.1 / s) (j.1 % s))
        (j.1 / s) (sDigit s bp.1.1 (j.1 / s)) = bp.1.1
      rw [replaceDigit_idem (Nat.mod_lt j.1 hs), replaceDigit_self])
  have hb0 : chunk m (code1GridLen k r s) (c j) bp.1 = 0 := by
    rw [← hb_eq]
    exact (hind _ a ha_mem rfl).1 ⟨sDigit s bp.1.1 (j.1 / s), sDigit_lt hs⟩
  have hbp := (chunk_apply m (code1GridLen k r s) (c j) bp.1 bp.2).symm.trans (congrFun hb0 bp.2)
  have hx_eq : (eBlock m (code1GridLen k r s) (bp.1, bp.2) : Fin (code1Subpacket k r s m)) = x :=
    (eBlock m (code1GridLen k r s)).apply_symm_apply x
  exact hx_eq ▸ hbp

/-- General direct-access repair corollary of `code1_hasLinearDirectAccessRepair`. -/
theorem code1_hasDirectAccessRepair {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hkK : k ≤ K)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    (j : Fin (k + r)) {G : Finset (Fin (k + r))}
    (hGsub : G ⊆ code1OtherNodes k r s j) (hGcard : G.card = k) :
    HasDirectAccessRepair
      (↑(code1 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) : Set (Fin (k + r) → Fin (code1Subpacket k r s m) → F))
      j (↑(code1HelperFinset k r s j G) : Set (Fin (k + r)))
      (fun _ ↦ code1AccessedCoords k r s m j) :=
  (code1_hasLinearDirectAccessRepair hs hsr hkK hA hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair j hGsub hGcard
    ).hasDirectAccessRepair

end DirectAccessRepair

/-! ### 3. Optimal Access Bandwidth of Generic Construction 1 (Theorem 3) -/

section OptimalAccess

private lemma finsum_accessedCoords_eq {k r s m : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r)
    {j : Fin (k + r)} {G : Finset (Fin (k + r))}
    (hGsub : G ⊆ code1OtherNodes k r s j) (hGcard : G.card = k) :
    (∑ᶠ _ : (↑(code1HelperFinset k r s j G) : Set (Fin (k + r))),
        Nat.card (code1AccessedCoords k r s m j)) =
      (k + s - 1) * Nat.card (code1AccessedCoords k r s m j) := by
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, smul_eq_mul, ncard_coe_code1HelperFinset hs hsr hGsub hGcard]

/-- Every node `j : Fin (k + r)` of `code1` possesses the optimal access property for
`d = k + s - 1` helper nodes. -/
theorem code1_isOptimalAccessNode {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hk : 1 ≤ k) (hkK : k ≤ K)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m)
    (j : Fin (k + r)) :
    IsOptimalAccessNode (code1 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) k (k + s - 1) j := by
  rw [isOptimalAccessNode_def]
  obtain ⟨G, hGsub, hGcard⟩ := exists_subset_code1OtherNodes_card hsr j
  set D : Set (Fin (k + r)) := ↑(code1HelperFinset k r s j G)
  set S : D → Set (Fin (code1Subpacket k r s m)) := fun _ ↦ code1AccessedCoords k r s m j
  have hbw :
      ((k + s - 1) - k + 1) * (∑ᶠ i : D, Nat.card (S i)) =
        (k + s - 1) * Fintype.card (Fin (code1Subpacket k r s m)) := by
    rw [Fintype.card_fin, finsum_accessedCoords_eq hs hsr hGsub hGcard]
    exact code1_access_bandwidth_eq hs j
  refine ⟨hk, by omega, by simp only [Fintype.card_fin]; omega,
    ⟨∑ᶠ i : D, Nat.card (S i), hbw.symm⟩, D, S, notMem_code1HelperFinset_self hs hGsub,
    ncard_coe_code1HelperFinset hs hsr hGsub hGcard,
    code1_hasLinearDirectAccessRepair hs hsr hkK hA hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair j hGsub hGcard,
    hbw⟩

/-- Generic Construction 1 achieves optimal access bandwidth with `d = k + s - 1` helper nodes
whenever the `(K + r, K, m)` base code is MDS. -/
theorem code1_hasOptimalAccessBandwidth {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hk : 1 ≤ k) (hkK : k ≤ K)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m) :
    HasOptimalAccessBandwidth (code1 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) k (k + s - 1) := by
  rw [hasOptimalAccessBandwidth_def]
  exact fun j ↦ code1_isOptimalAccessNode hs hsr hk hkK hA hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair j

/-- Complete optimal-access theorem for Generic Construction 1: `code1` achieves optimal access
bandwidth with `d = k + s - 1` helpers, and for every failed node `j` and every `k`-element
choice `G ⊆ code1OtherNodes k r s j` of free helpers combined with the `s - 1` designated helpers
`(code1GroupNodes k r s j).erase j`, linear direct-access repair recovers `j` by reading
`code1Subpacket k r s m / s` symbols per helper. -/
theorem code1_optimalAccess_designated_free {F : Type*} [Field F] {K k r s m : ℕ}
    (hs : 1 ≤ s) (hsr : s ≤ r) (hk : 1 ≤ k) (hkK : k ≤ K)
    {A : Fin r → Fin (K + r) → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) K)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m) :
    HasOptimalAccessBandwidth (code1 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) k (k + s - 1) ∧
      ∀ j : Fin (k + r),
        ((code1GroupNodes k r s j).erase j).card = s - 1 ∧
        (∃ G ⊆ code1OtherNodes k r s j, G.card = k) ∧
        ∀ G ⊆ code1OtherNodes k r s j, G.card = k →
          let D : Set (Fin (k + r)) := ↑(code1HelperFinset k r s j G)
          let S : D → Set (Fin (code1Subpacket k r s m)) :=
            fun _ ↦ code1AccessedCoords k r s m j
          j ∉ D ∧ D.ncard = k + s - 1 ∧
            HasLinearDirectAccessRepair (code1 K k r s m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) j D S ∧
            (∀ i : D, Nat.card (S i) = code1Subpacket k r s m / s) ∧
            ((k + s - 1) - k + 1) * (∑ᶠ i : D, Nat.card (S i)) =
              (k + s - 1) * code1Subpacket k r s m := by
  refine ⟨code1_hasOptimalAccessBandwidth hs hsr hk hkK hA hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair, fun j ↦
    ⟨card_code1GroupNodes_erase hs hsr j, exists_subset_code1OtherNodes_card hsr j,
      fun G hGsub hGcard ↦ ?_⟩⟩
  refine ⟨notMem_code1HelperFinset_self hs hGsub,
    ncard_coe_code1HelperFinset hs hsr hGsub hGcard,
    code1_hasLinearDirectAccessRepair hs hsr hkK hA hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair j hGsub hGcard,
    fun _ ↦ card_code1AccessedCoords_eq_div hs j, ?_⟩
  rw [finsum_accessedCoords_eq hs hsr hGsub hGcard]
  exact code1_access_bandwidth_eq hs j

end OptimalAccess

end Papers.arxiv_2511_09251
