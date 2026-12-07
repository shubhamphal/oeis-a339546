module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

namespace OeisA339546

open Filter MeasureTheory

/-- A finite set of `n` distinct points on the unit sphere in `R^3`. -/
def IsInscribedPointSet (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin 3))) : Prop :=
  S.card = n ∧ ∀ x ∈ S, ‖x‖ = 1

/-- Three-dimensional Euclidean volume of the convex hull of a finite point set `S` in `R^3`. -/
noncomputable def polyVolume (S : Finset (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  (volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))))).toReal

/-- Three-dimensional Euclidean volume `4 * pi / 3` of the unit ball in `R^3`. -/
noncomputable def unitBallVolume : ℝ :=
  4 * Real.pi / 3

/-- Volume deficit `4 * pi / 3 - polyVolume S` between the unit ball and `convexHull R S`. -/
noncomputable def volumeDeficit (S : Finset (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  unitBallVolume - polyVolume S

/-- Leading Fejes Toth-Gruber asymptotic volume-deficit constant `4 * pi ^ 2 / sqrt 3`. -/
noncomputable def fejesTothConstant : ℝ :=
  4 * Real.pi ^ 2 / Real.sqrt 3

/-- Ideal equilateral edge-length scale `sqrt (8 * pi / (sqrt 3 * n))` on the unit sphere. -/
noncomputable def hexEdgeScale (n : ℕ) : ℝ :=
  Real.sqrt (8 * Real.pi / (Real.sqrt 3 * (n : ℝ)))

/-- An `n`-point subset of the unit sphere whose convex hull attains the maximum volume among all
`n`-point subsets of the unit sphere. -/
def IsMaxVolumeInscribed (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsInscribedPointSet n S ∧
    ∀ T : Finset (EuclideanSpace ℝ (Fin 3)), IsInscribedPointSet n T → polyVolume T ≤ polyVolume S

/-- Two distinct vertices `x, y` form an exposed 1-face (edge) of `convexHull R S` when a closed
half-space contains `S` and meets `S` precisely in `{x, y}`. -/
def IsExposedEdge (S : Finset (EuclideanSpace ℝ (Fin 3)))
    (x y : EuclideanSpace ℝ (Fin 3)) : Prop :=
  x ≠ y ∧ ∃ u : EuclideanSpace ℝ (Fin 3), ∃ c : ℝ,
    inner ℝ u x = c ∧ inner ℝ u y = c ∧
      ∀ z ∈ S, z ≠ x → z ≠ y → inner ℝ u z < c

/-- The 1-skeleton graph of `convexHull R S` on vertex set `S`. -/
def oneSkeleton (S : Finset (EuclideanSpace ℝ (Fin 3))) : SimpleGraph S where
  Adj x y := IsExposedEdge S x.1 y.1
  symm := ⟨fun _ _ h =>
    ⟨h.1.symm, let ⟨u, c, hx, hy, hz⟩ := h.2
      ⟨u, c, hy, hx, fun z hzs hzy hzx => hz z hzs hzx hzy⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Degree (valence) of a vertex `u` in a finite simple graph `G`. -/
noncomputable def vertexDegree {V : Type} [Fintype V] (G : SimpleGraph V) (u : V) : ℕ :=
  Set.ncard {v : V | G.Adj u v}

/-- Minimum vertex valence of a finite simple graph `G`. -/
noncomputable def minValence {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf (vertexDegree G '' Set.univ)

/-- Number of vertices attaining the minimum valence of a finite simple graph `G`. -/
noncomputable def minValenceCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Set.ncard {u : V | vertexDegree G u = minValence G}

/-- Vertex 3-connectivity of a finite simple graph `G`: `G` has at least `4` vertices and remains
connected after removing any set `R` of at most `2` vertices. -/
def IsThreeConnected {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧
    ∀ R : Finset V, R.card ≤ 2 →
      ∀ u v : V, u ∉ R → v ∉ R →
        Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∉ R ∧ b ∉ R) u v

/-- A 3-connected planar triangulation on a finite vertex set `V`, presented via a genus-0
oriented triangular rotation system (all facial walks are 3-cycles, the rotation around every
vertex is a single cyclic orbit, and Euler's relation `2 |E| + 12 = 6 |V|` holds). -/
def IsThreeConnectedPlanarTriangulation {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsThreeConnected G ∧
    ∃ next : ∀ u v : V, G.Adj u v → V,
      (∀ u v : V, ∀ h : G.Adj u v,
        ∃ hvw : G.Adj v (next u v h), ∃ hwu : G.Adj (next u v h) u,
          next v (next u v h) hvw = u ∧ next (next u v h) u hwu = v) ∧
      (∀ u v₁ v₂ : V, G.Adj u v₁ → G.Adj u v₂ →
        Relation.ReflTransGen
          (fun a b => ∃ h : G.Adj u a, next a u h.symm = b) v₁ v₂) ∧
      (∑ u : V, vertexDegree G u) + 12 = 6 * Fintype.card V

/-- The extremal minimum-valence property of OEIS A339546: among all 3-connected planar
triangulations on `|V|` vertices, `G` maximizes the minimum vertex valence and, subject to that
maximum, minimizes the number of vertices attaining it. -/
def HasExtremalMinValence {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsThreeConnectedPlanarTriangulation G ∧
    ∀ H : SimpleGraph (Fin (Fintype.card V)), IsThreeConnectedPlanarTriangulation H →
      minValence H ≤ minValence G ∧
        (minValence H = minValence G → minValenceCount G ≤ minValenceCount H)

/-- A medial 3-connected planar triangulation in the sense of Goldberg, Grace, Berman-Hanes, and
OEIS A081621: every vertex degree equals the floor or ceiling of the Euler average degree
`6 - 12 / |V|` (so all degrees lie in `{5, 6}` when `|V| = 12` or `|V| >= 13`). -/
def IsMedialTriangulation {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsThreeConnectedPlanarTriangulation G ∧
    ∀ u : V,
      (6 * Fintype.card V - 12) / Fintype.card V ≤ vertexDegree G u ∧
        vertexDegree G u ≤ (6 * Fintype.card V - 13) / Fintype.card V + 1

/-- Total count of non-6-valent topological defects in a finite simple graph `G`. -/
noncomputable def nonHexDefectCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Set.ncard {u : V | vertexDegree G u ≠ 6}

/-- Count of positively curved defects (vertices of valence at most `5`) in `G`. -/
noncomputable def lowValenceDefectCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Set.ncard {u : V | vertexDegree G u ≤ 5}

/-- Count of negatively curved defects (vertices of valence at least `7`) in `G`. -/
noncomputable def highValenceDefectCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Set.ncard {u : V | 7 ≤ vertexDegree G u}

/-- Graph distance from the origin in the triangular lattice `Z^2` with edges `(+-1, 0)`,
`(0, +-1)`, and `(+-1, +-1)`. -/
def hexNorm (u : ℤ × ℤ) : ℕ :=
  if 0 ≤ u.1 * u.2 then max u.1.natAbs u.2.natAbs else u.1.natAbs + u.2.natAbs

/-- Finite hexagonal ball `H_R` of graph radius `R` around `(0, 0)` in the triangular lattice. -/
noncomputable def hexBall (R : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
    (fun u => hexNorm u ≤ R)

/-- Six-neighbor adjacency relation of the planar triangular lattice on `Z^2`. -/
def HexAdj (u v : ℤ × ℤ) : Prop :=
  hexNorm (v.1 - u.1, v.2 - u.2) = 1

/-- Positively oriented unit lattice triangles `(u, v, w)` of the triangular lattice. -/
def IsHexPosTriangle (u v w : ℤ × ℤ) : Prop :=
  (v = (u.1 + 1, u.2) ∧ w = (u.1 + 1, u.2 + 1)) ∨
    (v = (u.1 + 1, u.2 + 1) ∧ w = (u.1, u.2 + 1))

/-- Three-dimensional Euclidean scalar triple product `det (a, b, c)`. -/
def tripleProduct (a b c : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
    a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

/-- Orientation-preserving discrete map from the hexagonal ball `H_R` into the unit sphere `S^2`:
every vertex in `H_R` maps to `S^2` and every positively oriented unit triangle in `H_R` has
strictly positive scalar triple product (outward spherical orientation). -/
def IsOrientedHexSphereMap (R : ℕ) (p : ℤ × ℤ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ u ∈ hexBall R, ‖p u‖ = 1) ∧
    ∀ u ∈ hexBall R, ∀ v ∈ hexBall R, ∀ w ∈ hexBall R,
      IsHexPosTriangle u v w → 0 < tripleProduct (p u) (p v) (p w)

/-- Discrete quadratic edge-strain energy `(1 / 2) * sum (||p u - p v|| / s - 1) ^ 2` over all
ordered adjacent pairs in `hexBall R` at target edge length `s`. -/
noncomputable def hexStrainEnergy (R : ℕ) (s : ℝ)
    (p : ℤ × ℤ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ∑ u ∈ hexBall R, ∑ v ∈ hexBall R,
    if u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2) then
      if hexNorm (v.1 - u.1, v.2 - u.2) = 1 then (‖p u - p v‖ / s - 1) ^ 2 else 0
    else 0

private lemma vertexDegree_eq_card_filter {V : Type} [Fintype V] (G : SimpleGraph V) (u : V) :
    vertexDegree G u =
      (@Finset.filter V (fun v => G.Adj u v) (Classical.decPred _) Finset.univ).card := by
  classical unfold vertexDegree; rw [← Set.ncard_coe_finset]; congr 1; ext; simp

private lemma c1_minVal_le {V : Type} [Fintype V] (G : SimpleGraph V) (u : V) :
    minValence G ≤ vertexDegree G u := Nat.sInf_le ⟨u, Set.mem_univ u, rfl⟩

private lemma c1_exists_minVal {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ u : V, vertexDegree G u = minValence G :=
  by obtain ⟨u, -, hu⟩ := Nat.sInf_mem (s := vertexDegree G '' Set.univ)
       ⟨_, Classical.arbitrary V, Set.mem_univ _, rfl⟩
     exact ⟨u, hu⟩

private lemma three_le_vertexDegree_of_isThreeConnected {V : Type} [Fintype V]
    {G : SimpleGraph V} (hG : IsThreeConnected G) (u : V) : 3 ≤ vertexDegree G u := by
  classical
  rw [vertexDegree_eq_card_filter]; set R := Finset.univ.filter fun v => G.Adj u v
  by_contra hlt; have huR : u ∉ R := by simp [R]
  obtain ⟨v, -, hvn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := insert u R) (t := Finset.univ) (by
      rw [Finset.card_insert_of_notMem huR, Finset.card_univ]; have := hG.1; omega)
  cases Relation.ReflTransGen.cases_head (hG.2 R (by omega) u v huR
      (fun h => hvn (Finset.mem_insert_of_mem h))) with
  | inl h => exact hvn (h ▸ Finset.mem_insert_self u R)
  | inr h =>
    obtain ⟨w, ⟨ha, -, hw⟩, -⟩ := h
    exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ha⟩)

/-- Euler valence consequences for any 3-connected planar triangulation `G`: the minimum valence
is at most `5`; when it equals `5`, at least `12` vertices have valence `5`, with equality if and
only if every vertex of `G` has valence `5` or `6`. -/
theorem euler_minValence_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : IsThreeConnectedPlanarTriangulation G) :
    minValence G ≤ 5 ∧
      (minValence G = 5 →
        12 ≤ minValenceCount G ∧
          (minValenceCount G = 12 ↔ ∀ u : V, vertexDegree G u = 5 ∨ vertexDegree G u = 6)) := by
  classical
  obtain ⟨_, _, _, _, heu⟩ := hG
  have hm5 : minValence G ≤ 5 := by
    by_contra h
    have hs : (∑ _ : V, 6) ≤ ∑ u : V, vertexDegree G u :=
      Finset.sum_le_sum fun u _ => by have := c1_minVal_le G u; omega
    simp at hs; omega
  refine ⟨hm5, fun h5 => ?_⟩
  set A := Finset.univ.filter fun u : V => vertexDegree G u = minValence G
  set B := Finset.univ.filter fun u : V => ¬vertexDegree G u = minValence G
  have hmc : minValenceCount G = A.card := by
    unfold minValenceCount; rw [← Set.ncard_coe_finset]; congr 1; ext; simp [A]
  have hp : (∑ u : V, vertexDegree G u) =
      (∑ u ∈ A, vertexDegree G u) + ∑ u ∈ B, vertexDegree G u :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u : V => vertexDegree G u = minValence G) (vertexDegree G)).symm
  have hc : Fintype.card V = A.card + B.card := by
    simpa [A, B] using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (fun u : V => vertexDegree G u = minValence G)).symm
  have hsA : (∑ u ∈ A, vertexDegree G u) = 5 * A.card := by
    rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2, h5]]
    simp [Nat.mul_comm]
  have hB6 : ∀ u ∈ B, 6 ≤ vertexDegree G u := fun u hu => by
    have := (Finset.mem_filter.mp hu).2; have := c1_minVal_le G u; omega
  have hsB : 6 * B.card ≤ ∑ u ∈ B, vertexDegree G u := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum hB6
  rw [hmc]; refine ⟨by omega, ⟨fun h12 u => ?_, fun hall => ?_⟩⟩
  · by_cases hu : vertexDegree G u = 5
    · exact Or.inl hu
    · right; by_contra hu6
      have huB : u ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by rwa [h5]⟩
      have hlt := Finset.sum_lt_sum hB6 ⟨u, huB, by have := hB6 u huB; omega⟩
      simp only [Finset.sum_const, smul_eq_mul] at hlt; omega
  · have : (∑ u ∈ B, vertexDegree G u) = 6 * B.card := by
      refine (Finset.sum_congr rfl fun u hu =>
        (hall u).resolve_left (h5 ▸ (Finset.mem_filter.mp hu).2)).trans ?_
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    omega

private lemma isMedialTriangulation_iff_five_six {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 12 ∨ 14 ≤ Fintype.card V) :
    IsMedialTriangulation G ↔
      IsThreeConnectedPlanarTriangulation G ∧
        ∀ u : V, vertexDegree G u = 5 ∨ vertexDegree G u = 6 := by
  set n := Fintype.card V; rcases hn with h12 | h14
  · have hf : (6 * n - 12) / n = 5 := by rw [h12]
    have hc : (6 * n - 13) / n + 1 = 5 := by rw [h12]
    refine ⟨fun ⟨hG, hd⟩ => ⟨hG, fun u => Or.inl (by
        have h := hd u; change (6 * n - 12) / n ≤ _ ∧ _ ≤ (6 * n - 13) / n + 1 at h; omega)⟩,
      fun ⟨hG, hd⟩ => ⟨hG, fun u => ?_⟩⟩
    have h5 : ∀ v, 5 ≤ vertexDegree G v := fun v => by rcases hd v with h | h <;> omega
    have hu : vertexDegree G u = 5 := by
      by_contra hne; have heu := hG.2.choose_spec.2.2
      have hlt := Finset.sum_lt_sum (fun v _ => h5 v) ⟨u, Finset.mem_univ u, by have := h5 u; omega⟩
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt; omega
    change (6 * n - 12) / n ≤ _ ∧ _ ≤ (6 * n - 13) / n + 1; omega
  · have hf : (6 * n - 12) / n = 5 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hc : (6 * n - 13) / n = 5 := Nat.div_eq_of_lt_le (by omega) (by omega)
    exact ⟨fun ⟨hG, hd⟩ => ⟨hG, fun u => by
        have h := hd u; change (6 * n - 12) / n ≤ _ ∧ _ ≤ (6 * n - 13) / n + 1 at h; omega⟩,
      fun ⟨hG, hd⟩ => ⟨hG, fun u => by
        change (6 * n - 12) / n ≤ _ ∧ _ ≤ (6 * n - 13) / n + 1; rcases hd u with h | h <;> omega⟩⟩

private def c1_csc (L : List ℕ) (a b : ℕ) : Prop :=
 ∃ i, i < L.length ∧ L[i]? = some a ∧ L[(i + 1) % L.length]? = some b

private lemma c1_csc_map {L : List ℕ} {a b : ℕ} (f : ℕ → ℕ) :
    c1_csc L a b → c1_csc (L.map f) (f a) (f b) := fun ⟨i, hi, h1, h2⟩ =>
 ⟨i, by simpa using hi, by simp [h1], by simp [List.length_map, h2]⟩

private lemma c1_pig3 {α : Type} (R : Finset α) (hR : R.card ≤ 2) {a b c : α}
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : a ∉ R ∨ b ∉ R ∨ c ∉ R := by
 classical
 by_contra h
 have hc : (insert a (insert b ({c} : Finset α))).card ≤ R.card := Finset.card_le_card fun _ q =>
 by
  rcases Finset.mem_insert.mp q with rfl | q
  · exact Classical.not_not.mp fun g => h (Or.inl g)
  · rcases Finset.mem_insert.mp q with rfl | q
    · exact Classical.not_not.mp fun g => h (Or.inr (Or.inl g))
    · rw [Finset.mem_singleton.mp q]; exact Classical.not_not.mp fun g => h (Or.inr (Or.inr g))
 rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_insert_of_notMem (by simp [h3]),
  Finset.card_singleton] at hc; omega

private lemma c1_of_rot (n : ℕ) (hn4 : 4 ≤ n) (rot : ℕ → List ℕ)
    (hlen : ∀ u < n, (rot u).length = 5 ∨ (rot u).length = 6)
    (hnd : ∀ u < n, (rot u).Nodup) (hbnd : ∀ u < n, ∀ v ∈ rot u, v < n)
    (hns : ∀ u < n, u ∉ rot u)
    (hfc : ∀ u < n, ∀ a b, c1_csc (rot u) a b → c1_csc (rot b) u a)
    (heul : (∑ u : Fin n, (rot u.1).length) + 12 = 6 * n)
    (hcn : (∀ u < n, ∀ v < n, v ∈ rot u → u ∈ rot v) → ∀ R : Finset (Fin n), R.card ≤ 2 →
      ∃ r : Fin n, r ∉ R ∧ ∀ u : Fin n, u ∉ R →
        Relation.ReflTransGen (fun x y : Fin n => y.1 ∈ rot x.1 ∧ x ∉ R ∧ y ∉ R) r u) :
    ∃ G : SimpleGraph (Fin n), IsThreeConnectedPlanarTriangulation G ∧
      ∀ u, vertexDegree G u = 5 ∨ vertexDegree G u = 6 := by
 have mR : ∀ {L a b}, c1_csc L a b → b ∈ L := fun {_ _ _} ⟨_, _, _, h⟩ => List.mem_of_getElem? h
 have oM : ∀ {L a}, a ∈ L → ∃ b, c1_csc L a b := fun {L _} ha =>
  let ⟨i, hi, e⟩ := List.getElem_of_mem ha
  ⟨L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)), i, hi, by simp [hi, e],
   List.getElem?_eq_getElem _⟩
 have uq : ∀ {L : List ℕ}, L.Nodup → ∀ {a b c}, c1_csc L a b → c1_csc L a c → b = c :=
  fun {_} hn {_ _ _} ⟨i, hi, a1, e1⟩ ⟨j, hj, a2, e2⟩ => by
   rw [List.getElem?_eq_getElem hi, Option.some.injEq] at a1
   rw [List.getElem?_eq_getElem hj, Option.some.injEq] at a2
   obtain rfl := (hn.getElem_inj_iff (hi := hi) (hj := hj)).mp (a1.trans a2.symm)
   exact Option.some.inj (e1.symm.trans e2)
 have sy : ∀ u < n, ∀ v < n, v ∈ rot u → u ∈ rot v := fun u hu v _ hv =>
  let ⟨b, hb⟩ := oM hv; mR (hfc b (hbnd u hu b (mR hb)) u v (hfc u hu v b hb))
 classical
 let G : SimpleGraph (Fin n) :=
  { Adj := fun u v => v.1 ∈ rot u.1, symm := ⟨fun u v h => sy u.1 u.2 v.1 v.2 h⟩
    loopless := ⟨fun u => hns u.1 u.2⟩ }
 have dg : ∀ u : Fin n, vertexDegree G u = (rot u.1).length := fun u => by
  rw [vertexDegree_eq_card_filter, ← (rot u.1).toFinset_card_of_nodup (hnd u.1 u.2)]
  refine Finset.card_bij (fun v _ => v.1)
   (fun _ h => by simp only [Finset.mem_filter] at h; exact List.mem_toFinset.mpr h.2)
   (fun _ _ _ _ => Fin.ext) fun m hm => ⟨⟨m, hbnd u.1 u.2 m (List.mem_toFinset.mp hm)⟩,
    by simp only [Finset.mem_filter]; exact ⟨Finset.mem_univ _, List.mem_toFinset.mp hm⟩, rfl⟩
 have hx : ∀ u v : Fin n, G.Adj u v → ∃ w : Fin n, c1_csc (rot v.1) u.1 w.1 := fun u v h =>
  let ⟨w, hw⟩ := oM (sy u.1 u.2 v.1 v.2 h); ⟨⟨w, hbnd v.1 v.2 w (mR hw)⟩, hw⟩
 refine ⟨G, ⟨⟨by simpa using hn4, fun R hR u v hu hv => ?_⟩, fun u v h => (hx u v h).choose,
  fun u v h => ?_, fun u v₁ v₂ h₁ h₂ => ?_, by
   simpa only [Finset.card_univ, Fintype.card_fin, dg] using heul⟩,
  fun u => dg u ▸ hlen u.1 u.2⟩
 · obtain ⟨r, hr, hp⟩ := hcn sy R hR
   have rv : ∀ x y, Relation.ReflTransGen (fun a b : Fin n => b.1 ∈ rot a.1 ∧ a ∉ R ∧ b ∉ R) x y →
       Relation.ReflTransGen (fun a b : Fin n => b.1 ∈ rot a.1 ∧ a ∉ R ∧ b ∉ R) y x := by
    intro x y h; induction h with
    | refl => exact .refl
    | tail _ ab ih =>
      exact (Relation.ReflTransGen.single ⟨sy _ (Fin.is_lt _) _ (Fin.is_lt _) ab.1,
       ab.2.2, ab.2.1⟩).trans ih
   exact (rv _ _ (hp u hu)).trans (hp v hv)
 · have h1 := (hx u v h).choose_spec; have h2 := hfc v.1 v.2 _ _ h1
   have h3 := hfc _ (hx u v h).choose.2 _ _ h2
   exact ⟨mR h1, mR h2, Fin.ext (uq (hnd _ (hx u v h).choose.2) (hx _ _ (mR h1)).choose_spec h2),
    Fin.ext (uq (hnd u.1 u.2) (hx _ _ (mR h2)).choose_spec h3)⟩
 · obtain ⟨i₁, hi₁, e₁⟩ := List.getElem_of_mem h₁; obtain ⟨i₂, hi₂, e₂⟩ := List.getElem_of_mem h₂
   set L := (rot u.1).length; have hL : 0 < L := by have := hlen u.1 u.2; omega
   let f (j : ℕ) : Fin n := ⟨(rot u.1)[j % L]'(Nat.mod_lt j hL),
    hbnd u.1 u.2 _ (List.getElem_mem _)⟩
   have ch : ∀ m, Relation.ReflTransGen (fun a b : Fin n => ∃ h : G.Adj u a,
       (hx a u h.symm).choose = b) (f i₁) (f (i₁ + m)) := fun m => by
    induction m with
    | zero => exact .refl
    | succ m ih =>
      have ha : G.Adj u (f (i₁ + m)) := List.getElem_mem _
      exact ih.trans (.single ⟨ha, Fin.ext (uq (hnd u.1 u.2) (hx _ u ha.symm).choose_spec
       ⟨(i₁ + m) % L, Nat.mod_lt _ hL, List.getElem?_eq_getElem _,
        by simp [f, L, Nat.mod_add_mod, add_assoc]⟩)⟩)
   have f1 : f i₁ = v₁ := Fin.ext (by simp [f, L, Nat.mod_eq_of_lt hi₁, e₁])
   have f2 : f (i₁ + (L + i₂ - i₁)) = v₂ := Fin.ext (by
    simp [f, L, show i₁ + (L + i₂ - i₁) = i₂ + 1 * L by omega, Nat.mod_eq_of_lt hi₂, e₂])
   simpa [f1, f2] using ch (L + i₂ - i₁)

private def c1_rL (n u : ℕ) : List ℕ :=
 if u = 0 then [1, 5, 4, 3, 2]
 else if u = 1 then [0, 2, 7, 6, 5]
 else if u < 5 then [0, u + 1, u + 6, u + 5, u - 1]
 else if u = 5 then if n = 12 then [0, 1, 6, 10, 4] else [0, 1, 6, 11, 10, 4]
 else [1, 7, 12, 11, 5]

private def c1_rot (n u : ℕ) : List ℕ :=
 if u < (if n = 12 then 6 else 7) then c1_rL n u
 else if n - 1 - u < (if n = 12 then 6 else 7) then (c1_rL n (n - 1 - u)).map (n - 1 - ·)
 else [u - 6, u - 5, u + 1, u + 6, u + 5, u - 1]

private lemma c1_m5 {a b c d e u v : ℕ} (h : (a = u ∧ b = v) ∨ (b = u ∧ c = v) ∨
    (c = u ∧ d = v) ∨ (d = u ∧ e = v) ∨ (e = u ∧ a = v)) : c1_csc [a, b, c, d, e] u v := by
 rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
 exacts [⟨0, by simp, rfl, rfl⟩, ⟨1, by simp, rfl, rfl⟩, ⟨2, by simp, rfl, rfl⟩,
  ⟨3, by simp, rfl, rfl⟩, ⟨4, by simp, rfl, by simp⟩]

private lemma c1_m6 {a b c d e f u v : ℕ} (h : (a = u ∧ b = v) ∨ (b = u ∧ c = v) ∨
    (c = u ∧ d = v) ∨ (d = u ∧ e = v) ∨ (e = u ∧ f = v) ∨ (f = u ∧ a = v)) :
    c1_csc [a, b, c, d, e, f] u v := by
 rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
 exacts [⟨0, by simp, rfl, rfl⟩, ⟨1, by simp, rfl, rfl⟩, ⟨2, by simp, rfl, rfl⟩,
  ⟨3, by simp, rfl, rfl⟩, ⟨4, by simp, rfl, rfl⟩, ⟨5, by simp, rfl, by simp⟩]

private lemma c1_csc_rot {L : List ℕ} {a b : ℕ} (k : ℕ) :
    c1_csc (L.rotate k) a b ↔ c1_csc L a b := by
 have fw : ∀ (M : List ℕ) (m : ℕ), c1_csc M a b → c1_csc (M.rotate m) a b :=
  fun M m ⟨i, hi, h1, h2⟩ => by
   have hL : 0 < M.length := by omega
   set j := (i + M.length - m % M.length) % M.length
   have hj : j < M.length := Nat.mod_lt _ hL
   have e1 : (j + m) % M.length = i := by
    have hm := Nat.mod_lt m hL
    rw [← Nat.add_mod_mod, Nat.mod_add_mod,
     show i + M.length - m % M.length + m % M.length = i + 1 * M.length by omega,
     Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
   have h1' : (M.rotate m)[j]? = some a := by
    rw [List.getElem?_eq_getElem (by simpa using hj), List.getElem_rotate,
     ← List.getElem?_eq_getElem, e1, h1]
   have h2' : (M.rotate m)[(j + 1) % (M.rotate m).length]? = some b := by
    have hj1 : (j + 1) % M.length < (M.rotate m).length := by simpa using Nat.mod_lt _ hL
    simp only [List.length_rotate, List.getElem?_eq_getElem hj1, List.getElem_rotate,
     Nat.mod_add_mod, show j + 1 + m = j + m + 1 by omega, ← List.getElem?_eq_getElem]
    rwa [← Nat.mod_add_mod, e1]
   exact ⟨j, by simpa using hj, h1', h2'⟩
 exact ⟨fun h => by
  have h' := fw _ (L.length - k % L.length) h
  by_cases h0 : L.length = 0
  · obtain ⟨_, hi, _⟩ := h; simp [h0] at hi
  · have hk := Nat.mod_lt k (Nat.pos_of_ne_zero h0)
    rwa [List.rotate_rotate, ← List.rotate_mod,
     show (k + (L.length - k % L.length)) % L.length = 0 by
      rw [← Nat.mod_add_mod, show k % L.length + (L.length - k % L.length) = L.length by omega,
       Nat.mod_self], List.rotate_zero] at h', fw L k⟩

private lemma c1_rot_pal {n u : ℕ} (hn : n = 12 ∨ 14 ≤ n) (hu : u < n) :
    ∃ k, (c1_rot n (n - 1 - u)).rotate k = (c1_rot n u).map (n - 1 - ·) := by
 have e : n - 1 - (n - 1 - u) = u := by omega
 set c := if n = 12 then 6 else 7
 have hc : 2 * c ≤ n := by dsimp [c]; split_ifs <;> omega
 dsimp only [c1_rot]
 by_cases h1 : u < c
 · exact ⟨0, by change List.rotate (if n - 1 - u < c then _ else _) 0 =
                 List.map _ (if u < c then _ else _)
                rw [List.rotate_zero, if_pos h1, if_neg (by omega), e, if_pos h1]⟩
 · by_cases h2 : n - 1 - u < c
   · refine ⟨0, ?_⟩
     change List.rotate (if n - 1 - u < c then _ else _) 0 = List.map _ (if u < c then _ else _)
     rw [List.rotate_zero, if_pos h2, if_neg h1, if_pos h2, List.map_map]
     suffices ∀ x ∈ c1_rL n (n - 1 - u), n - 1 - (n - 1 - x) = x by
      simpa [Function.comp_def] using (List.map_congr_left this).symm
     intro x hx; have : n - 1 - u < 7 := h2.trans_le (by dsimp [c]; split_ifs <;> omega)
     interval_cases (n - 1 - u) <;>
      (simp only [c1_rL, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff] at hx
       try split_ifs at hx) <;> simp at hx <;> omega
   · refine ⟨3, ?_⟩
     have : 6 ≤ u ∧ u + 6 < n := by dsimp [c] at h1 h2; split_ifs at h1 h2 <;> omega
     change List.rotate (if n - 1 - u < c then _ else _) 3 = List.map _ (if u < c then _ else _)
     rw [if_neg h2, if_neg h1, if_neg (by omega), if_neg h2]
     simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.cons.injEq, and_true]
     exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma c1_rot_fc {n u a b : ℕ} (hn : n = 12 ∨ 14 ≤ n) (hu : u < n)
    (h : c1_csc (c1_rot n u) a b) : c1_csc (c1_rot n b) u a := by
 have lp : ∀ v, 2 * v < n → ∀ x y, c1_csc (c1_rot n v) x y → c1_csc (c1_rot n y) v x := by
  intro v hv x y ⟨i, hi, hx, hy⟩
  by_cases hn12 : n = 12
  · subst hn12; have : v < 6 := by omega
    interval_cases v <;>
     (simp only [c1_rot, c1_rL, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff,
       List.length_cons, List.length_nil] at hi hx hy
      interval_cases i <;>
       (simp only [Nat.reduceAdd, Nat.reduceMod, List.getElem?_cons_zero,
         List.getElem?_cons_succ, Option.some.injEq] at hx hy; subst hx hy
        simp only [c1_rot, c1_rL, List.map_cons, List.map_nil, ↓reduceIte, Nat.reduceLT,
         Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd]
        exact c1_m5 (by omega)))
  have h14 : 14 ≤ n := hn.resolve_left hn12
  by_cases hv7 : v < 7
  · interval_cases v <;>
     (simp only [c1_rot, hn12, c1_rL, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff,
       List.length_cons, List.length_nil] at hi hx hy
      interval_cases i <;>
       (simp only [Nat.reduceAdd, Nat.reduceMod, List.getElem?_cons_zero,
         List.getElem?_cons_succ, Option.some.injEq] at hx hy; subst hx hy))
    all_goals
     first
     | (simp only [c1_rot, c1_rL, hn12, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff,
         Nat.reduceSub, Nat.reduceAdd]
        first | exact c1_m5 (by omega) | exact c1_m6 (by omega))
     | (simp only [c1_rot, hn12, ↓reduceIte, Nat.reduceLT]
        split_ifs with g2
        · have : n < 20 := by omega
          interval_cases n <;>
           (simp only [c1_rL, hn12, List.map_cons, List.map_nil, ↓reduceIte, Nat.reduceLT,
             Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd]
            first | exact c1_m5 (by omega) | exact c1_m6 (by omega))
        · exact c1_m6 (by omega))
  · have hvr : ¬n - 1 - v < 7 := by omega
    simp only [c1_rot, hn12, ↓reduceIte, hv7, hvr, List.length_cons, List.length_nil] at hi hx hy
    interval_cases i <;>
     simp only [Nat.reduceAdd, Nat.reduceMod, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq] at hx hy
    all_goals
     by_cases g1 : y < 7
     · subst hx hy; first | (exfalso; omega) |
       (have : v < 13 := by omega
        interval_cases v <;> first | (exfalso; omega) |
         (simp only [c1_rot, c1_rL, hn12, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff,
           Nat.reduceSub, Nat.reduceAdd]
          first | exact c1_m5 (by omega) | exact c1_m6 (by omega)))
     · by_cases g2 : n - 1 - y < 7
       · rw [show c1_rot n y = (c1_rL n (n - 1 - y)).map (n - 1 - ·) by
          simp only [c1_rot, hn12, ↓reduceIte, g1, g2]]
         generalize hw : n - 1 - y = w at g2 ⊢
         subst hx hy
         interval_cases w <;> first | (exfalso; omega) |
          (dsimp only [c1_rL]; simp only [hn12, List.map_cons, List.map_nil, ↓reduceIte,
            Nat.reduceLT, Nat.reduceEqDiff]
           first
           | exact c1_m5 (Or.inl ⟨by omega, by omega⟩)
           | exact c1_m5 (Or.inr (Or.inl ⟨by omega, by omega⟩))
           | exact c1_m5 (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
           | exact c1_m5 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
           | exact c1_m5 (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
           | exact c1_m6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
           | exact c1_m6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
       · rw [show c1_rot n y = [y - 6, y - 5, y + 1, y + 6, y + 5, y - 1] by
          simp only [c1_rot, hn12, ↓reduceIte, g1, g2]]
         subst hx hy
         first
         | exact c1_m6 (Or.inl ⟨by omega, by omega⟩)
         | exact c1_m6 (Or.inr (Or.inl ⟨by omega, by omega⟩))
         | exact c1_m6 (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
         | exact c1_m6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
         | exact c1_m6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
         | exact c1_m6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))
 by_cases h2 : 2 * u < n; · exact lp u h2 a b h
 have hb : ∀ v < n, ∀ z ∈ c1_rot n v, z < n := fun v hv z hz => by
  rw [c1_rot] at hz; by_cases c1 : v < (if n = 12 then 6 else 7)
  · rw [if_pos c1] at hz; have : v < 7 := by split_ifs at c1 <;> omega
    interval_cases v <;>
     (simp only [c1_rL, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff] at hz
      try split_ifs at hz) <;> (simp at hz; split_ifs at c1 <;> omega)
  · rw [if_neg c1] at hz; by_cases c2 : n - 1 - v < (if n = 12 then 6 else 7)
    · rw [if_pos c2] at hz; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; omega
    · rw [if_neg c2] at hz; simp at hz; split_ifs at c2 <;> omega
 have ha' : a < n := hb u hu a (by obtain ⟨_, _, e, _⟩ := h; exact List.mem_of_getElem? e)
 have hb' : b < n := hb u hu b (by obtain ⟨_, _, _, e⟩ := h; exact List.mem_of_getElem? e)
 obtain ⟨k1, hk1⟩ := c1_rot_pal hn hu
 have hp := (c1_csc_rot k1).mp (hk1 ▸ c1_csc_map (n - 1 - ·) h)
 obtain ⟨k2, hk2⟩ := c1_rot_pal hn (by omega : n - 1 - b < n)
 have hr := (c1_csc_rot k2).mp (hk2 ▸ c1_csc_map (n - 1 - ·) (lp (n - 1 - u) (by omega) _ _ hp))
 rwa [show n - 1 - (n - 1 - b) = b by omega, show n - 1 - (n - 1 - u) = u by omega,
  show n - 1 - (n - 1 - a) = a by omega] at hr

/-- Existence of a medial 3-connected planar triangulation on `n` vertices (achieving minimum
valence `5` and exactly `12` degree-`5` vertices) for `n = 12` and every `n >= 14`
(Goldberg-Grace-Berman-Hanes; `n = 13` is the sole classical non-existence exception). -/
theorem exists_medial_triangulation (n : ℕ) (hn : n = 12 ∨ 14 ≤ n) :
    ∃ H : SimpleGraph (Fin n),
      IsMedialTriangulation H ∧ minValence H = 5 ∧ minValenceCount H = 12 := by
 have hb : ∀ u < n, ((c1_rot n u).length = 5 ∨ (c1_rot n u).length = 6) ∧
     (c1_rot n u).Nodup ∧ (∀ v ∈ c1_rot n u, v < n) ∧ u ∉ c1_rot n u := by
  have lp : ∀ u, 2 * u < n → ((c1_rot n u).length = 5 ∨ (c1_rot n u).length = 6) ∧
      (c1_rot n u).Nodup ∧ (∀ v ∈ c1_rot n u, v < n) ∧ u ∉ c1_rot n u := fun u hu => by
   set c := if n = 12 then 6 else 7
   have hc : (n = 12 ∧ c = 6) ∨ (14 ≤ n ∧ c = 7) := by
    rcases hn with rfl | h; exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨h, if_neg (by omega)⟩]
   have er : c1_rot n u = if u < c then c1_rL n u else if n - 1 - u < c then
       (c1_rL n (n - 1 - u)).map (n - 1 - ·) else [u - 6, u - 5, u + 1, u + 6, u + 5, u - 1] := rfl
   rw [er]
   by_cases c1 : u < c
   · simp only [c1, ↓reduceIte]; have : u < 7 := by omega
     interval_cases u <;>
      (simp only [c1_rL, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff]; try split_ifs) <;>
      simp <;> omega
   · rw [if_neg c1, if_neg (by omega)]
     exact ⟨Or.inr rfl, by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_or, not_false_eq_true, and_true]; exact ⟨⟨by omega, by omega, by omega,
       by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega,
       by omega⟩, ⟨by omega, by omega⟩, by omega⟩, by simp; omega, by simp; omega⟩
  intro u hu; by_cases h2 : 2 * u < n; · exact lp u h2
  obtain ⟨l, d, b, s⟩ := lp (n - 1 - u) (by omega)
  obtain ⟨k, hk⟩ := c1_rot_pal hn (by omega : n - 1 - u < n)
  rw [show n - 1 - (n - 1 - u) = u by omega] at hk
  have hl' : (c1_rot n u).length = (c1_rot n (n - 1 - u)).length := by
   simpa using congrArg List.length hk
  have hm' : ∀ v, v ∈ c1_rot n u ↔ v ∈ (c1_rot n (n - 1 - u)).map (n - 1 - ·) := fun v => by
   rw [← hk, List.mem_rotate]
  exact ⟨hl' ▸ l, List.nodup_rotate.mp (hk.symm ▸ d.map_on fun x hx y hy _ => by
    have := b x hx; have := b y hy; omega),
   fun v hv => by obtain ⟨w, _, rfl⟩ := List.mem_map.mp ((hm' v).mp hv); omega,
   fun hv => by obtain ⟨w, hw, _⟩ := List.mem_map.mp ((hm' u).mp hv); have := b w hw
                exact s ((show w = n - 1 - u by omega) ▸ hw)⟩
 obtain ⟨H, hH, hd⟩ := c1_of_rot n (by omega) (c1_rot n) (fun u h => (hb u h).1)
  (fun u h => (hb u h).2.1) (fun u h => (hb u h).2.2.1) (fun u h => (hb u h).2.2.2)
  (fun _ hu _ _ => c1_rot_fc hn hu) (by
   rcases hn with rfl | h14
   · have : ∀ u : Fin 12, (c1_rot 12 u.1).length = 5 := fun ⟨u, hu⟩ => by
      interval_cases u <;> rfl
     simp [this]
   · classical
     let p5 (m : ℕ) : Prop := m < 5 ∨ m = 6 ∨ m = n - 7 ∨ n - 5 ≤ m
     have ne12 : n ≠ 12 := by omega
     have hl : ∀ u : Fin n, (c1_rot n u.1).length + (if p5 u.1 then 1 else 0) = 6 :=
      fun ⟨u, hu⟩ => by
       by_cases g1 : u < 7
       · interval_cases u <;>
          (rw [show c1_rot n _ = c1_rL n _ from if_pos (by simp [ne12])]
           simp only [c1_rL, ne12, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff,
            List.length_cons, List.length_nil]
           split_ifs with hp <;> (dsimp only [p5] at hp; omega))
       · by_cases g2 : n - 1 - u < 7
         · rw [show c1_rot n u = (c1_rL n (n - 1 - u)).map (n - 1 - ·) by
            simp only [c1_rot, ne12, ↓reduceIte, g1, g2], List.length_map]
           generalize hw : n - 1 - u = w at g2 ⊢
           interval_cases w <;>
            (simp only [c1_rL, ne12, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff,
              List.length_cons, List.length_nil]
             split_ifs with hp <;> (dsimp only [p5] at hp; omega))
         · rw [show c1_rot n u = [u - 6, u - 5, u + 1, u + 6, u + 5, u - 1] by
            simp only [c1_rot, ne12, ↓reduceIte, g1, g2], if_neg (by dsimp [p5]; omega)]; rfl
     let L5 : List ℕ := [0, 1, 2, 3, 4, 6, n - 7, n - 5, n - 4, n - 3, n - 2, n - 1]
     have nd5 : L5.Nodup :=
      (by simp only [L5, List.isChain_cons_cons, List.isChain_singleton, and_true]; omega :
       L5.IsChain (· < ·)).pairwise.imp ne_of_lt
     have c5 : (Finset.univ.filter fun u : Fin n => p5 u.1).card = 12 := by
      rw [show (12 : ℕ) = L5.length from rfl, ← L5.toFinset_card_of_nodup nd5]
      exact Finset.card_bij (fun u _ => u.1) (fun ⟨u, hu⟩ h => List.mem_toFinset.mpr
        (by have := (Finset.mem_filter.mp h).2; simp only [p5, L5, List.mem_cons,
         List.not_mem_nil, or_false] at this ⊢; omega))
       (fun _ _ _ _ => Fin.ext) fun m hm => by
        have hm' := List.mem_toFinset.mp hm
        refine ⟨⟨m, by simp [L5] at hm'; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simp only [L5, List.mem_cons, List.not_mem_nil, or_false, p5] at hm' ⊢; omega
     have hs : (∑ u : Fin n, ((c1_rot n u.1).length + if p5 u.1 then 1 else 0)) = 6 * n := by
      simp [hl, mul_comm]
     rwa [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, c5] at hs)
  (fun sy R hR => by
   let E (x y : Fin n) := y.1 ∈ c1_rot n x.1 ∧ x ∉ R ∧ y ∉ R
   let f (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt _ (by omega)⟩
   have fe : ∀ k (h : k < n), f k = ⟨k, h⟩ := fun k h => Fin.ext (Nat.mod_eq_of_lt h)
   have fn : ∀ {a b}, a < n → b < n → a ≠ b → f a ≠ f b := fun ha hb ne e =>
    ne (by simpa [f, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg Fin.val e)
   have ad : ∀ a < n, ∀ b < n, b ∈ c1_rot n a → f a ∉ R → f b ∉ R →
       Relation.ReflTransGen E (f a) (f b) := fun a ha b hb m ra rb =>
    .single ⟨by simpa [f, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using m, ra, rb⟩
   have md : ∀ a < n, ∀ b < n, b ∈ c1_rot n a ↔ a ∈ c1_rot n b :=
    fun a ha b hb => ⟨sy a ha b hb, sy b hb a ha⟩
   have c5 : ∀ a ∈ Finset.Icc 1 5, ∀ b ∈ Finset.Icc 1 5, f a ∉ R → f b ∉ R →
       Relation.ReflTransGen E (f a) (f b) := fun a ha b hb ra rb => by
    have rl : ∀ u ≤ 5, c1_rot n u = c1_rL n u := fun u hu =>
     if_pos (by split_ifs <;> omega)
    by_cases r0' : f 0 ∉ R
    · obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha; obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
      exact (ad a (by omega) 0 (by omega) (by
        rw [rl a ha2]; interval_cases a <;> (simp [c1_rL]; try split_ifs) <;> simp) ra r0').trans
       (ad 0 (by omega) b (by omega) (by
        rw [rl 0 (by omega)]; interval_cases b <;> simp [c1_rL]) r0' rb)
    have h0 := Classical.not_not.mp r0'
    let cy (k : ℕ) := k % 5 + 1
    have st : ∀ k, f (cy k) ∉ R → f (cy (k + 1)) ∉ R →
        Relation.ReflTransGen E (f (cy k)) (f (cy (k + 1))) := fun k r1 r2 => by
     have km := Nat.mod_lt k (by omega : 0 < 5)
     exact ad _ (by dsimp [cy]; omega) _ (by dsimp [cy]; omega) (by
      rw [rl _ (by dsimp [cy]; omega)]
      have h5 : (k + 1) % 5 = (k % 5 + 1) % 5 := (Nat.mod_add_mod k 5 1).symm
      dsimp only [cy]; rw [h5]
      interval_cases (k % 5) <;> (simp only [c1_rL, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff,
       Nat.reduceAdd, Nat.reduceMod]; try split_ifs) <;> simp) r1 r2
    have fw : ∀ (p q : ℕ), (∀ t ≤ q, f (cy (p + t)) ∉ R) →
        Relation.ReflTransGen E (f (cy p)) (f (cy (p + q))) := by
     intro p q; induction q with
     | zero => exact fun _ => .refl
     | succ q ih =>
       exact fun g => (ih fun t ht => g t (by omega)).trans
        (by simpa [add_assoc] using st (p + q) (g q (by omega)) (g (q + 1) le_rfl))
    have bw : ∀ x y, Relation.ReflTransGen E x y → Relation.ReflTransGen E y x := by
     intro x y h; induction h with
     | refl => exact .refl
     | tail _ pq ih => exact (Relation.ReflTransGen.single
       ⟨sy _ (by exact Fin.is_lt _) _ (Fin.is_lt _) pq.1, pq.2.2, pq.2.1⟩).trans ih
    simp only [Finset.mem_Icc] at ha hb
    set d1 := (b + 5 - a) % 5; set d2 := (a + 5 - b) % 5
    have ea : cy (a - 1) = a := by dsimp [cy]; omega
    have eb : cy (b - 1) = b := by dsimp [cy]; omega
    by_cases ok : ∀ t ≤ d1, f (cy (a - 1 + t)) ∉ R
    · convert fw (a - 1) d1 ok using 1
      · rw [ea]
      · congr 1; dsimp [cy, d1]; omega
    · refine bw _ _ ?_; convert fw (b - 1) d2 fun t ht rt => ?_ using 1
      · rw [eb]
      · congr 1; dsimp [cy, d2]; omega
      · have ⟨s, hs, rs⟩ : ∃ s ≤ d1, f (cy (a - 1 + s)) ∈ R := by
         by_contra g; exact ok fun s hs rs => g ⟨s, hs, rs⟩
        have ne : cy (a - 1 + s) ≠ cy (b - 1 + t) := fun e => by
         have s0 : s ≠ 0 := fun z => ra (by simpa [z, ea] using rs)
         have t0 : t ≠ 0 := fun z => rb (by simpa [z, eb] using rt)
         have s1 : s ≠ d1 := fun z => rb (by rwa [z, show cy (a - 1 + d1) = b by
          dsimp [cy, d1]; omega] at rs)
         dsimp [cy, d1, d2] at *; omega
        rcases c1_pig3 R hR (a := f 0) (b := f (cy (a - 1 + s))) (c := f (cy (b - 1 + t)))
         (fn (by omega) (by dsimp [cy]; omega) (by dsimp [cy]; omega))
         (fn (by omega) (by dsimp [cy]; omega) (by dsimp [cy]; omega))
         (fn (by dsimp [cy]; omega) (by dsimp [cy]; omega) ne)
         with g | g | g <;> exact g ‹_›
   have ⟨r0, hr0, rr⟩ : ∃ r0 ∈ Finset.Icc 1 5, f r0 ∉ R := by
    rcases c1_pig3 R hR (a := f 1) (b := f 2) (c := f 3)
     (fn (by omega) (by omega) (by omega))
     (fn (by omega) (by omega) (by omega))
     (fn (by omega) (by omega) (by omega)) with g | g | g
    exacts [⟨1, by simp, g⟩, ⟨2, by simp, g⟩, ⟨3, by simp, g⟩]
   have go : ∀ k, k < n → f k ∉ R → Relation.ReflTransGen E (f r0) (f k) := fun k => by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk rk
      by_cases k0 : k = 0
      · subst k0; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hr0
        exact ad r0 (by omega) 0 (by omega) (by
         rw [show c1_rot n r0 = c1_rL n r0 from if_pos (by split_ifs <;> omega)]
         interval_cases r0 <;> (simp [c1_rL]; try split_ifs) <;> simp) rr rk
      by_cases k5 : k ≤ 5; · exact c5 r0 hr0 k (Finset.mem_Icc.mpr ⟨by omega, k5⟩) rr rk
      by_cases k6 : k = 6
      · subst k6
        have m6 : ∀ j ∈ ({1, 5, 7} : Finset ℕ), 6 ∈ c1_rot n j := fun j hj => by
         rw [← md 6 (by omega) j (by simp at hj; omega)]
         rcases hn with rfl | h14
         · simp [c1_rot, c1_rL] at hj ⊢; omega
         · rw [c1_rot, if_pos (by split_ifs <;> omega)]; simp [c1_rL] at hj ⊢; omega
        by_cases r1 : f 1 ∉ R
        · exact (ih 1 (by omega) (by omega) r1).trans
           (ad 1 (by omega) 6 (by omega) (m6 1 (by simp)) r1 rk)
        by_cases r5 : f 5 ∉ R
        · exact (ih 5 (by omega) (by omega) r5).trans
           (ad 5 (by omega) 6 (by omega) (m6 5 (by simp)) r5 rk)
        have h15 : f 1 ≠ f 5 := fn (by omega) (by omega) (by omega)
        have r7 : f 7 ∉ R := fun g => by
         rcases c1_pig3 R hR (c := f 7) h15
          (fn (by omega) (by omega) (by omega))
          (fn (by omega) (by omega) (by omega)) with q | q | q
         exacts [q (Classical.not_not.mp r1), q (Classical.not_not.mp r5), q g]
        have r2 : f 2 ∉ R := fun g => by
         rcases c1_pig3 R hR (c := f 2) h15
          (fn (by omega) (by omega) (by omega))
          (fn (by omega) (by omega) (by omega)) with q | q | q
         exacts [q (Classical.not_not.mp r1), q (Classical.not_not.mp r5), q g]
        have m27 : 7 ∈ c1_rot n 2 := by rw [c1_rot, if_pos (by split_ifs <;> omega)]; simp [c1_rL]
        exact ((ih 2 (by omega) (by omega) r2).trans
         (ad 2 (by omega) 7 (by omega) m27 r2 r7)).trans
         (ad 7 (by omega) 6 (by omega) (m6 7 (by simp)) r7 rk)
      have ⟨a, b, c, hlt⟩ : ∃ a b c, a < b ∧ b < c ∧ c < k ∧
          a ∈ c1_rot n k ∧ b ∈ c1_rot n k ∧ c ∈ c1_rot n k := by
       by_cases kl : k = n - 1
       · refine ⟨k - 3, k - 2, k - 1, by omega, by omega, by omega, ?_⟩
         have er : c1_rot n k = [n - 2, n - 6, n - 5, n - 4, n - 3] := by
          subst kl; rw [c1_rot, if_neg (by split_ifs <;> omega),
           show n - 1 - (n - 1) = 0 by omega, if_pos (by split_ifs <;> omega)]
          simp only [c1_rL, ↓reduceIte, List.map_cons, List.map_nil, List.cons.injEq, and_true]
          exact ⟨by omega, by omega, by omega, by omega, by omega⟩
         rw [er]; exact ⟨by simp; omega, by simp; omega, by simp; omega⟩
       · refine ⟨k - 6, k - 5, k - 1, by omega, by omega, by omega, ?_⟩
         rw [c1_rot]; by_cases g1 : k < (if n = 12 then 6 else 7)
         · exfalso; split_ifs at g1 <;> omega
         rw [if_neg g1]; by_cases g2 : n - 1 - k < (if n = 12 then 6 else 7)
         · rw [if_pos g2]; have hw : n - 1 - k < 7 := by split_ifs at g2 <;> omega
           generalize ew : n - 1 - k = w at hw ⊢
           interval_cases w <;> first | (exfalso; omega) |
            ((simp only [c1_rL, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff]; try split_ifs) <;>
             (simp only [List.map_cons, List.mem_cons]; exact ⟨by omega, by omega, by omega⟩))
         · rw [if_neg g2]; simp
      have ⟨w, wk, mw, rw'⟩ : ∃ w < k, w ∈ c1_rot n k ∧ f w ∉ R := by
       rcases c1_pig3 R hR (a := f a) (b := f b) (c := f c)
        (fn (by omega) (by omega) (by omega))
        (fn (by omega) (by omega) (by omega))
        (fn (by omega) (by omega) (by omega)) with g | g | g
       exacts [⟨a, by omega, hlt.2.2.2.1, g⟩, ⟨b, by omega, hlt.2.2.2.2.1, g⟩,
        ⟨c, hlt.2.2.1, hlt.2.2.2.2.2, g⟩]
      exact (ih w wk (by omega) rw').trans
       (ad w (by omega) k hk (sy k hk w (by omega) mw) rw' rk)
   exact ⟨f r0, rr, fun ⟨u, hu⟩ ru => by simpa [fe u hu] using go u hu (by rwa [fe u hu])⟩)
 classical
 have d1 : (6 * n - 12) / n < 6 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
 refine ⟨H, ⟨hH, fun u => by
  simp only [Fintype.card_fin]
  rcases hd u with h | h
  · have : 4 ≤ (6 * n - 13) / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega); omega
  · have : 14 ≤ n := hn.resolve_left fun e => by
     obtain ⟨_, _, _, _, he⟩ := hH; simp only [Fintype.card_fin, e] at he
     have hs : 61 ≤ ∑ v : Fin n, vertexDegree H v := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), h]
      have : 5 * (n - 1) ≤ ∑ v ∈ Finset.univ.erase u, vertexDegree H v := by
       simpa [Finset.card_erase_of_mem (Finset.mem_univ u), e] using
        Finset.sum_le_sum fun v (_ : v ∈ Finset.univ.erase u) =>
         show 5 ≤ vertexDegree H v by have := hd v; omega
      omega
     omega
    have : 5 ≤ (6 * n - 13) / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega); omega⟩, ?_⟩
 obtain ⟨eb1, eb2⟩ := euler_minValence_bound H hH
 have m5 : minValence H = 5 := le_antisymm eb1
  (le_csInf ⟨_, ⟨0, by omega⟩, Set.mem_univ _, rfl⟩ (by rintro _ ⟨v, _, rfl⟩; have := hd v; omega))
 obtain ⟨_, eb3⟩ := eb2 m5; exact ⟨m5, eb3.mpr hd⟩

/-- Exact equivalence between Hugo Pfoertner's OEIS A339546 extremal minimum-valence condition and
Goldberg-Grace-Berman-Hanes mediality (OEIS A081621) for `|V| = 12` and all `|V| >= 14`. -/
theorem hasExtremalMinValence_iff_isMedial {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 12 ∨ 14 ≤ Fintype.card V) :
    HasExtremalMinValence G ↔ IsMedialTriangulation G := by
  rw [isMedialTriangulation_iff_five_six G hn]
  obtain ⟨H₀, hH₀, hm₀, hc₀⟩ := exists_medial_triangulation (Fintype.card V) hn
  refine ⟨fun ⟨hG, hx⟩ => ?_, fun ⟨hG, hd⟩ => ?_⟩
  · have heu := euler_minValence_bound G hG; obtain ⟨h1, h2⟩ := hx H₀ hH₀.1
    have hm : minValence G = 5 := by omega
    exact ⟨hG, (heu.2 hm).2.mp (by have := h2 (by omega); have := (heu.2 hm).1; omega)⟩
  · have heu := euler_minValence_bound G hG
    have : Nonempty V := Fintype.card_pos_iff.mp (by have := hG.1.1; omega)
    obtain ⟨u, hu⟩ := c1_exists_minVal G
    have hm : minValence G = 5 := by have := heu.1; rcases hd u with h | h <;> omega
    refine ⟨hG, fun H hH => ?_⟩; have hE := euler_minValence_bound H hH
    exact ⟨by omega, fun _ => (heu.2 hm).2.mpr hd ▸ (hE.2 (by omega)).1⟩

private lemma pi_bounds_d4 : (31415 / 10000 : ℝ) < Real.pi ∧ Real.pi < 31416 / 10000 := by
 have st : ∀ (F f : ℝ → ℝ), F 0 = 0 → (∀ t, HasDerivAt F (f t) t) → (∀ t ≥ 0, 0 ≤ f t) →
     ∀ x ≥ 0, 0 ≤ F x := fun F f h0 hd hf x hx => h0 ▸ monotoneOn_of_deriv_nonneg (convex_Ici 0)
  (fun t _ => (hd t).continuousAt.continuousWithinAt)
  (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  (fun t ht => (hd t).deriv.symm ▸ hf t (interior_subset ht)) (Set.mem_Ici.mpr le_rfl) hx hx
 have dp : ∀ (n : ℕ) (t : ℝ), HasDerivAt (fun x : ℝ => x ^ (n + 1) / (n + 1).factorial)
     (t ^ n / n.factorial) t := fun n t => ((hasDerivAt_pow (n + 1) t).div_const _).congr_deriv
  (by rw [Nat.factorial_succ]; push_cast; field_simp [(by positivity : (0 : ℝ) < n + 1).ne'])
 let f2 (x : ℝ) := Real.cos x - 1 + x ^ 2 / (2 : ℕ).factorial
 let f3 (x : ℝ) := Real.sin x - x + x ^ 3 / (3 : ℕ).factorial
 let f4 (x : ℝ) := 1 - x ^ 2 / (2 : ℕ).factorial + x ^ 4 / (4 : ℕ).factorial - Real.cos x
 let f5 (x : ℝ) := x - x ^ 3 / (3 : ℕ).factorial + x ^ 5 / (5 : ℕ).factorial - Real.sin x
 let f6 (x : ℝ) := Real.cos x - 1 + x ^ 2 / (2 : ℕ).factorial - x ^ 4 / (4 : ℕ).factorial +
  x ^ 6 / (6 : ℕ).factorial
 let f7 (x : ℝ) := Real.sin x - x + x ^ 3 / (3 : ℕ).factorial - x ^ 5 / (5 : ℕ).factorial +
  x ^ 7 / (7 : ℕ).factorial
 have c2 := st f2 (fun t => t - Real.sin t) (by simp [f2]) (fun t => (((Real.hasDerivAt_cos t).sub
  (hasDerivAt_const t 1)).add (dp 1 t)).congr_deriv (by simp; ring1))
  fun t ht => sub_nonneg.mpr (Real.sin_le ht)
 have s3 := st f3 f2 (by simp [f3]) (fun t => (((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add
  (dp 2 t)).congr_deriv rfl) c2
 have c4 := st f4 f3 (by simp [f4]) (fun t => ((((hasDerivAt_const t 1).sub (dp 1 t)).add
  (dp 3 t)).sub (Real.hasDerivAt_cos t)).congr_deriv (by dsimp only [f3]; ring1)) s3
 have s5 := st f5 f4 (by simp [f5]) (fun t => ((((hasDerivAt_id t).sub (dp 2 t)).add (dp 4 t)).sub
  (Real.hasDerivAt_sin t)).congr_deriv rfl) c4
 have c6 := st f6 f5 (by simp [f6]) (fun t => (((((Real.hasDerivAt_cos t).sub
  (hasDerivAt_const t 1)).add (dp 1 t)).sub (dp 3 t)).add (dp 5 t)).congr_deriv
  (by dsimp only [f5]; ring1)) s5
 have s7 := st f7 f6 (by simp [f7]) (fun t => (((((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add
  (dp 2 t)).sub (dp 4 t)).add (dp 6 t)).congr_deriv rfl) c6
 have sm : ∀ {a b}, -(Real.pi / 2) ≤ a → a ≤ Real.pi / 2 → -(Real.pi / 2) ≤ b → b ≤ Real.pi / 2 →
     Real.sin a < Real.sin b → a < b := fun ha1 ha2 hb1 hb2 h => lt_of_not_ge fun g =>
  not_le_of_gt h (Real.strictMonoOn_sin.monotoneOn ⟨hb1, hb2⟩ ⟨ha1, ha2⟩ g)
 have p3 := Real.two_le_pi; have p4 := Real.pi_le_four
 have hlo : (31415 / 60000 : ℝ) < Real.pi / 6 := sm (by linarith) (by linarith) (by linarith)
  (by linarith) (by
   have h := s5 (31415 / 60000) (by norm_num1); rw [Real.sin_pi_div_six]
   simp only [f5, Nat.factorial] at h; norm_num1 at h; linarith)
 have hhi : Real.pi / 6 < 31416 / 60000 := sm (by linarith) (by linarith) (by linarith)
  (by linarith) (by
   have h := s7 (31416 / 60000) (by norm_num1); rw [Real.sin_pi_div_six]
   simp only [f7, Nat.factorial] at h; norm_num1 at h; linarith)
 exact ⟨by linarith, by linarith⟩

private lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private abbrev c2_E := EuclideanSpace ℝ (Fin 3)

private noncomputable abbrev c2_rn (w : ℝ × ℝ) : ℝ := Real.sqrt (1 + w.1 ^ 2 + w.2 ^ 2)

private lemma onbOf3 {e₁ e₂ p₀ : EuclideanSpace ℝ (Fin 3)}
    (horth : Orthonormal ℝ ![e₁, e₂, p₀]) :
    ∃ B : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      ∀ j : Fin 3, B j = (![e₁, e₂, p₀] : Fin 3 → EuclideanSpace ℝ (Fin 3)) j :=
 ⟨(basisOfOrthonormalOfCardEqFinrank horth (by simp)).toOrthonormalBasis
  (by rwa [coe_basisOfOrthonormalOfCardEqFinrank]), fun _ => by
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]⟩

private lemma onb_expand {e₁ e₂ p₀ : EuclideanSpace ℝ (Fin 3)}
    (horth : Orthonormal ℝ (![e₁, e₂, p₀] : Fin 3 → EuclideanSpace ℝ (Fin 3)))
    (v : EuclideanSpace ℝ (Fin 3)) :
    v = inner ℝ v e₁ • e₁ + inner ℝ v e₂ • e₂ + inner ℝ v p₀ • p₀ := by
 obtain ⟨B, hB⟩ := onbOf3 horth; have h := (B.sum_repr' v).symm
 rw [Fin.sum_univ_three, hB 0, hB 1, hB 2] at h
 simpa only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, real_inner_comm]
  using h

private lemma onb_lin {e₁ e₂ p₀ : EuclideanSpace ℝ (Fin 3)}
    (horth : Orthonormal ℝ (![e₁, e₂, p₀] : Fin 3 → EuclideanSpace ℝ (Fin 3)))
    (a b c : ℝ) :
    inner ℝ (a • e₁ + b • e₂ + c • p₀) e₁ = a ∧
      inner ℝ (a • e₁ + b • e₂ + c • p₀) e₂ = b ∧
      inner ℝ (a • e₁ + b • e₂ + c • p₀) p₀ = c ∧
      ‖a • e₁ + b • e₂ + c • p₀‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
 have e0 : ‖e₁‖ = 1 := horth.1 0; have e1 : ‖e₂‖ = 1 := horth.1 1; have e2 : ‖p₀‖ = 1 := horth.1 2
 have g01 : inner ℝ e₁ e₂ = 0 := horth.2 (i := 0) (j := 1) (by simp)
 have g02 : inner ℝ e₁ p₀ = 0 := horth.2 (i := 0) (j := 2) (by simp)
 have g12 : inner ℝ e₂ p₀ = 0 := horth.2 (i := 1) (j := 2) (by simp)
 have g10 : inner ℝ e₂ e₁ = 0 := by rwa [real_inner_comm]
 have g20 : inner ℝ p₀ e₁ = 0 := by rwa [real_inner_comm]
 have g21 : inner ℝ p₀ e₂ = 0 := by rwa [real_inner_comm]
 have i1 : inner ℝ (a • e₁ + b • e₂ + c • p₀) e₁ = a := by
  simp [inner_add_left, inner_smul_left, e0, g10, g20]
 have i2 : inner ℝ (a • e₁ + b • e₂ + c • p₀) e₂ = b := by
  simp [inner_add_left, inner_smul_left, g01, e1, g21]
 have i3 : inner ℝ (a • e₁ + b • e₂ + c • p₀) p₀ = c := by
  simp [inner_add_left, inner_smul_left, g02, g12, e2]
 refine ⟨i1, i2, i3, ?_⟩; rw [← real_inner_self_eq_norm_sq]
 simp only [inner_add_right, inner_smul_right, i1, i2, i3]; ring1

private lemma mp_image_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) (he : MeasurableEmbedding f) (s : Set α) :
    ν (f '' s) = μ s := by
 rw [← hf.map_eq, he.map_apply, Set.preimage_image_eq s he.injective]

private lemma unitBallVolume_eq :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = ENNReal.ofReal unitBallVolume := by
 rw [EuclideanSpace.volume_ball]
 simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, unitBallVolume]; congr 1
 have hg : Real.Gamma ((3 : ℕ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (3 / 2 : ℝ) + 1 by norm_num1, Real.Gamma_add_one (by norm_num1),
   show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num1, Real.Gamma_add_one (by norm_num1),
   Real.Gamma_one_half_eq]; ring1
 have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
 rw [hg, pow_succ', sq, Real.mul_self_sqrt Real.pi_pos.le]; field_simp [hp]

private lemma polyVolume_le_unitBallVolume {n : ℕ} {S : Finset (EuclideanSpace ℝ (Fin 3))}
    (hS : IsInscribedPointSet n S) : polyVolume S ≤ unitBallVolume := by
 have h : volume (convexHull ℝ (S : Set c2_E)) ≤ ENNReal.ofReal unitBallVolume := by
  rw [← unitBallVolume_eq, ← Measure.addHaar_closedBall_eq_addHaar_ball]
  exact measure_mono (convexHull_min
   (fun x hx => by simp [dist_eq_norm, hS.2 x (Finset.mem_coe.mp hx)]) (convex_closedBall 0 1))
 simpa [polyVolume, ENNReal.toReal_ofReal (show 0 ≤ unitBallVolume by
  unfold unitBallVolume; positivity)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private noncomputable def c2_gC (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
 let s := (c2_rn (q 0, q 1))⁻¹; ![q 2 * s * q 0, q 2 * s * q 1, q 2 * s]

private noncomputable def c2_gCD (q : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
 let s := (c2_rn (q 0, q 1))⁻¹; let t := s ^ 3
 let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
 ContinuousLinearMap.pi ![
  (q 2 * (1 + q 1 ^ 2) * t) • p 0 + (-(q 2 * q 0 * q 1 * t)) • p 1 + (q 0 * s) • p 2,
  (-(q 2 * q 0 * q 1 * t)) • p 0 + (q 2 * (1 + q 0 ^ 2) * t) • p 1 + (q 1 * s) • p 2,
  (-(q 2 * q 0 * t)) • p 0 + (-(q 2 * q 1 * t)) • p 1 + s • p 2]

private lemma c2_gC_props :
    (∀ q, HasFDerivAt c2_gC (c2_gCD q) q ∧ (c2_gCD q).det = q 2 ^ 2 * (c2_rn (q 0, q 1))⁻¹ ^ 3) ∧
    Set.InjOn c2_gC {q | 0 < q 2} := by
 refine ⟨fun q => ⟨?_, ?_⟩, fun a ha b hb he => ?_⟩
 · set d := 1 + q 0 ^ 2 + q 1 ^ 2; have hd : 0 < d := by positivity
   set s := (Real.sqrt d)⁻¹; have hr : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
   let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
   have h0 : HasFDerivAt (fun r : Fin 3 → ℝ => 1 + r 0 ^ 2 + r 1 ^ 2)
       ((2 * q 0) • p 0 + (2 * q 1) • p 1) q :=
    (((hasFDerivAt_const (1 : ℝ) q).add (((p 0).hasFDerivAt (x := q)).pow 2)).add
     (((p 1).hasFDerivAt (x := q)).pow 2)).congr_fderiv (by ext v; simp [p])
   have h1 : HasFDerivAt (fun r : Fin 3 → ℝ => (c2_rn (r 0, r 1))⁻¹)
       ((-(q 0 * s ^ 3)) • p 0 + (-(q 1 * s ^ 3)) • p 1) q :=
    ((hasDerivAt_inv hr).comp_hasFDerivAt q
     ((Real.hasDerivAt_sqrt hd.ne').comp_hasFDerivAt q h0)).congr_fderiv (by
      ext v; change -(Real.sqrt d ^ 2)⁻¹ * (_ * ((2 * q 0) * v 0 + (2 * q 1) * v 1)) =
       -(q 0 * s ^ 3) * v 0 + -(q 1 * s ^ 3) * v 1; simp only [s]; field_simp [hr]; ring1)
   have h2 : HasFDerivAt (fun r : Fin 3 → ℝ => r 2 * (c2_rn (r 0, r 1))⁻¹)
       ((-(q 2 * q 0 * s ^ 3)) • p 0 + (-(q 2 * q 1 * s ^ 3)) • p 1 + s • p 2) q :=
    (((p 2).hasFDerivAt (x := q)).mul h1).congr_fderiv (by ext v; simp [p, s, d, c2_rn]; ring1)
   have hs : s = d * s ^ 3 := by rw [← Real.sq_sqrt hd.le]; simp only [s]; field_simp [hr]
   have hde : d = 1 + q 0 ^ 2 + q 1 ^ 2 := rfl
   have hse : (Real.sqrt (1 + q 0 ^ 2 + q 1 ^ 2))⁻¹ = s := rfl
   refine hasFDerivAt_pi.mpr fun i => ?_; fin_cases i
   · exact (h2.mul ((p 0).hasFDerivAt (x := q))).congr_fderiv (by
      ext v; change _ = (c2_gCD q v) 0
      simp only [c2_gCD, ContinuousLinearMap.pi_apply, Fin.isValue, Matrix.cons_val_zero,
       add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, p, c2_rn, hse]
      linear_combination q 2 * v 0 * hs - q 2 * s ^ 3 * v 0 * hde)
   · exact (h2.mul ((p 1).hasFDerivAt (x := q))).congr_fderiv (by
      ext v; change _ = (c2_gCD q v) 1
      simp only [c2_gCD, ContinuousLinearMap.pi_apply, Fin.isValue, Matrix.cons_val_one,
       Matrix.cons_val_zero, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
       p, c2_rn, hse]
      linear_combination q 2 * v 1 * hs - q 2 * s ^ 3 * v 1 * hde)
   · simpa [c2_gC, c2_gCD, c2_rn, d, s, p] using h2
 · set d := 1 + q 0 ^ 2 + q 1 ^ 2; have hd : 0 < d := by positivity
   set s := (c2_rn (q 0, q 1))⁻¹; have hr : c2_rn (q 0, q 1) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
   have hs : s ^ 2 * d = 1 := by
    have : c2_rn (q 0, q 1) ^ 2 = d := Real.sq_sqrt hd.le
    rw [← this]; simp only [s]; field_simp [hr]
   change LinearMap.det (c2_gCD q : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = q 2 ^ 2 * s ^ 3
   rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)), Matrix.det_fin_three]
   simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    ContinuousLinearMap.coe_coe, c2_gCD, ContinuousLinearMap.pi_apply,
    add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, Pi.single_apply,
    ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add,
    show (c2_rn (q 0, q 1))⁻¹ = s from rfl]
   calc _ = q 2 ^ 2 * s ^ 3 * (s ^ 2 * d) ^ 2 := by simp only [d]; ring1
     _ = q 2 ^ 2 * s ^ 3 := by rw [hs, one_pow, mul_one]
 · change 0 < a 2 at ha; change 0 < b 2 at hb
   have sb : 0 < (c2_rn (b 0, b 1))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
   have e2 : a 2 * (c2_rn (a 0, a 1))⁻¹ = b 2 * (c2_rn (b 0, b 1))⁻¹ := by
    simpa [c2_gC] using congrFun he 2
   have x0 : a 0 = b 0 := mul_left_cancel₀ (mul_pos hb sb).ne'
    (by have h := congrFun he 0; dsimp only [c2_gC, Matrix.cons_val_zero] at h; rwa [e2] at h)
   have x1 : a 1 = b 1 := mul_left_cancel₀ (mul_pos hb sb).ne'
    (by have h := congrFun he 1; dsimp only [c2_gC, Matrix.cons_val_one] at h; rwa [e2] at h)
   have x2 : a 2 = b 2 := mul_right_cancel₀ sb.ne' (by simpa [x0, x1] using e2)
   ext i; fin_cases i <;> assumption

private lemma c2_fiso {e₁ e₂ p₀ : c2_E} (ho : Orthonormal ℝ ![e₁, e₂, p₀]) :
    MeasurePreserving (fun v : Fin 3 → ℝ => v 0 • e₁ + v 1 • e₂ + v 2 • p₀) volume volume ∧
    MeasurableEmbedding (fun v : Fin 3 → ℝ => v 0 • e₁ + v 1 • e₂ + v 2 • p₀) := by
 obtain ⟨B, hB⟩ := onbOf3 ho
 have he : (fun v : Fin 3 → ℝ => v 0 • e₁ + v 1 • e₂ + v 2 • p₀) =
     fun v => B.repr.symm ((WithLp.equiv 2 (Fin 3 → ℝ)).symm v) := by
  ext v : 1; rw [← B.repr.symm_apply_apply (v 0 • e₁ + v 1 • e₂ + v 2 • p₀)]; congr 1
  ext j; rw [B.repr_apply_apply, hB, real_inner_comm]
  have l := onb_lin ho (v 0) (v 1) (v 2); fin_cases j <;> simp [l.1, l.2.1, l.2.2.1]
 rw [he]; exact ⟨B.repr.symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 3)),
  B.repr.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding.comp
   (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding⟩

private lemma lintegral_sq_Ioo {a b : ℝ} (_ : 0 ≤ a) (hab : a ≤ b) :
    (∫⁻ t in Set.Ioo a b, ENNReal.ofReal (t ^ 2)) =
      ENNReal.ofReal ((b ^ 3 - a ^ 3) / 3) := by
 rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
   (((continuous_pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Set.Ioo_subset_Icc_self) (Filter.Eventually.of_forall fun _ => sq_nonneg _),
  ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
  intervalIntegral.integral_eq_sub_of_hasDerivAt
   (fun t _ => ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring1))
   ((continuous_pow 2).intervalIntegrable a b), sub_div]

private lemma measurableSet_frameGnomCone
    {e₁ e₂ p₀ : EuclideanSpace ℝ (Fin 3)} (horth : Orthonormal ℝ ![e₁, e₂, p₀])
    {U : Set (ℝ × ℝ)} (hU : MeasurableSet U) :
    MeasurableSet ((fun q : Fin 3 → ℝ =>
      (q 2 * (Real.sqrt (1 + q 0 ^ 2 + q 1 ^ 2))⁻¹) • (q 0 • e₁ + q 1 • e₂ + p₀)) ''
        {q : Fin 3 → ℝ | (q 0, q 1) ∈ U ∧ 0 < q 2 ∧ q 2 < 1}) := by
 set E : Set (Fin 3 → ℝ) := {q | (q 0, q 1) ∈ U ∧ 0 < q 2 ∧ q 2 < 1}
 let gi : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y =>
  ![y 0 / y 2, y 1 / y 2, Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)]
 have him : ((fun q : Fin 3 → ℝ => (q 2 * (Real.sqrt (1 + q 0 ^ 2 + q 1 ^ 2))⁻¹) •
     (q 0 • e₁ + q 1 • e₂ + p₀)) '' E) =
     (fun v : Fin 3 → ℝ => v 0 • e₁ + v 1 • e₂ + v 2 • p₀) '' (c2_gC '' E) := by
  rw [← Set.image_comp]
  exact Set.image_congr fun q _ => by simp [c2_gC, c2_rn, smul_add, smul_smul]
 have hs : c2_gC '' E = {y | 0 < y 2} ∩ gi ⁻¹' E := by
  ext y; refine ⟨fun ⟨q, hq, hy⟩ => ?_, fun ⟨hy, hi⟩ => ⟨gi y, hi, ?_⟩⟩
  · subst hy; set r := c2_rn (q 0, q 1); have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 < q 2 * r⁻¹ := mul_pos hq.2.1 (inv_pos.mpr hr)
    have he : gi (c2_gC q) = q := by
     ext i; fin_cases i
     · simp [gi, c2_gC, r, mul_div_cancel_left₀ _ h2.ne']
     · simp [gi, c2_gC, r, mul_div_cancel_left₀ _ h2.ne']
     · simp only [gi, c2_gC, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, vec3_two]
       rw [show (q 2 * r⁻¹ * q 0) ^ 2 + (q 2 * r⁻¹ * q 1) ^ 2 + (q 2 * r⁻¹) ^ 2 =
        q 2 ^ 2 * (r⁻¹ ^ 2 * (1 + q 0 ^ 2 + q 1 ^ 2)) by ring1, inv_pow,
        show r ^ 2 = 1 + q 0 ^ 2 + q 1 ^ 2 from Real.sq_sqrt (by positivity),
        inv_mul_cancel₀ (by positivity), mul_one, Real.sqrt_sq hq.2.1.le]
    exact ⟨by simpa [c2_gC] using h2, by simpa [he] using hq⟩
  · change 0 < y 2 at hy
    have h : Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * (c2_rn (y 0 / y 2, y 1 / y 2))⁻¹ = y 2 := by
     rw [c2_rn, show 1 + (y 0 / y 2) ^ 2 + (y 1 / y 2) ^ 2 = (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) / y 2 ^ 2
      by field_simp [hy.ne']; ring1, Real.sqrt_div (by positivity), Real.sqrt_sq hy.le, inv_div,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']
    ext i; fin_cases i <;> simp [c2_gC, gi, vec3_two, h, mul_div_cancel₀ _ hy.ne']
 have hE : MeasurableSet E := (((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) hU).inter
  ((isOpen_lt continuous_const (continuous_apply 2)).measurableSet.inter
   (isOpen_lt (continuous_apply 2) continuous_const).measurableSet)
 have hg : Measurable gi := measurable_pi_iff.mpr fun i => by
  fin_cases i <;> dsimp only [gi, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
   vec3_two] <;> fun_prop
 rw [him, hs]; exact (c2_fiso horth).2.measurableSet_image'
  ((isOpen_lt continuous_const (continuous_apply 2)).measurableSet.inter (hg hE))

private lemma volume_frameGnomCone_region
    (e₁ e₂ p₀ : EuclideanSpace ℝ (Fin 3)) (horth : Orthonormal ℝ ![e₁, e₂, p₀])
    (U : Set (ℝ × ℝ)) (hU : MeasurableSet U)
    (a b : ℝ × ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (h0a : ∀ w ∈ U, 0 ≤ a w) (hab : ∀ w ∈ U, a w ≤ b w) :
    volume ((fun q : Fin 3 → ℝ =>
      (q 2 * (Real.sqrt (1 + q 0 ^ 2 + q 1 ^ 2))⁻¹) • (q 0 • e₁ + q 1 • e₂ + p₀)) ''
        {q : Fin 3 → ℝ | (q 0, q 1) ∈ U ∧ a (q 0, q 1) < q 2 ∧ q 2 < b (q 0, q 1)}) =
    ∫⁻ w in U, ENNReal.ofReal
      (((b w ^ 3 - a w ^ 3) / 3) * (Real.sqrt (1 + w.1 ^ 2 + w.2 ^ 2))⁻¹ ^ 3) := by
 obtain ⟨hF, hFe⟩ := c2_fiso horth; obtain ⟨hfd, hinj⟩ := c2_gC_props
 set E : Set (Fin 3 → ℝ) := {q | (q 0, q 1) ∈ U ∧ a (q 0, q 1) < q 2 ∧ q 2 < b (q 0, q 1)}
 have him : ((fun q : Fin 3 → ℝ => (q 2 * (Real.sqrt (1 + q 0 ^ 2 + q 1 ^ 2))⁻¹) •
     (q 0 • e₁ + q 1 • e₂ + p₀)) '' E) =
     (fun v : Fin 3 → ℝ => v 0 • e₁ + v 1 • e₂ + v 2 • p₀) '' (c2_gC '' E) := by
  rw [← Set.image_comp]
  exact Set.image_congr fun q _ => by simp [c2_gC, c2_rn, smul_add, smul_smul]
 have hp : Measurable fun q : Fin 3 → ℝ => (q 0, q 1) :=
  (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
 have hE : MeasurableSet E := (hp hU).inter ((measurableSet_lt (ha.comp hp)
  (measurable_pi_apply 2)).inter (measurableSet_lt (measurable_pi_apply 2) (hb.comp hp)))
 rw [him, mp_image_eq hF hFe, ← setLIntegral_one,
  lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hE (fun q _ => (hfd q).1.hasFDerivWithinAt)
   (hinj.mono fun q hq => lt_of_le_of_lt (h0a _ hq.1) hq.2.1),
  setLIntegral_congr_fun hE fun q _ => by
   rw [mul_one, (hfd q).2, abs_of_nonneg (by positivity)], ← lintegral_indicator hE]
 let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
  ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
 have hm : MeasurePreserving e volume volume :=
  ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
   (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
 have hgm : AEMeasurable (fun z : ℝ × (ℝ × ℝ) => E.indicator
     (fun q : Fin 3 → ℝ => ENNReal.ofReal (q 2 ^ 2 * (c2_rn (q 0, q 1))⁻¹ ^ 3)) (e.symm z))
     (volume.prod volume) :=
  (((Measurable.ennreal_ofReal (by unfold c2_rn; fun_prop)).indicator hE).comp
   e.symm.measurable).aemeasurable
 rw [← hm.symm.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod,
  MeasureTheory.lintegral_prod_symm _ hgm, ← lintegral_indicator hU]
 refine lintegral_congr fun w => ?_
 by_cases hw : w ∈ U
 · simp only [Set.indicator_of_mem hw]
   have hs : ∀ t, E.indicator (fun q : Fin 3 → ℝ => ENNReal.ofReal
       (q 2 ^ 2 * (Real.sqrt (1 + q 0 ^ 2 + q 1 ^ 2))⁻¹ ^ 3)) (e.symm (t, w)) =
       (Set.Ioo (a w) (b w)).indicator (fun x => ENNReal.ofReal (x ^ 2)) t *
        ENNReal.ofReal ((Real.sqrt (1 + w.1 ^ 2 + w.2 ^ 2))⁻¹ ^ 3) := fun t => by
    have c0 : e.symm (t, w) 0 = w.1 := rfl; have c1 : e.symm (t, w) 1 = w.2 := rfl
    have c2 : e.symm (t, w) 2 = t := rfl
    by_cases ht : t ∈ Set.Ioo (a w) (b w)
    · rw [Set.indicator_of_mem (show e.symm (t, w) ∈ E from
       ⟨by simp [c0, c1, hw], by simpa [c0, c1, c2] using ht⟩),
       Set.indicator_of_mem ht, c0, c1, c2, ENNReal.ofReal_mul (sq_nonneg t)]
    · rw [Set.indicator_of_notMem fun h => ht (by simpa [c0, c1, c2] using h.2),
       Set.indicator_of_notMem ht, zero_mul]
   simp_rw [hs]
   rw [lintegral_mul_const _ ((measurable_id'.pow_const 2).ennreal_ofReal.indicator
     measurableSet_Ioo), lintegral_indicator measurableSet_Ioo,
    lintegral_sq_Ioo (h0a w hw) (hab w hw), ← ENNReal.ofReal_mul
     (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (h0a w hw) (hab w hw) 3)) (by norm_num1))]
 · simp [Set.indicator_of_notMem hw, show ∀ t, e.symm (t, w) ∉ E from fun _ h => hw h.1]

private lemma barycentric_sq_identity (w₀ w₁ w₂ : ℝ × ℝ) (u₀ u₁ u₂ : ℝ)
    (hu : u₀ + u₁ + u₂ = 1) :
    let w : ℝ × ℝ := (u₀ * w₀.1 + u₁ * w₁.1 + u₂ * w₂.1, u₀ * w₀.2 + u₁ * w₁.2 + u₂ * w₂.2)
    u₀ * (w₀.1 ^ 2 + w₀.2 ^ 2) + u₁ * (w₁.1 ^ 2 + w₁.2 ^ 2) + u₂ * (w₂.1 ^ 2 + w₂.2 ^ 2) -
        (w.1 ^ 2 + w.2 ^ 2) =
      u₀ * u₁ * ((w₀.1 - w₁.1) ^ 2 + (w₀.2 - w₁.2) ^ 2) +
        u₁ * u₂ * ((w₁.1 - w₂.1) ^ 2 + (w₁.2 - w₂.2) ^ 2) +
        u₂ * u₀ * ((w₂.1 - w₀.1) ^ 2 + (w₂.2 - w₀.2) ^ 2) := by
 intro w; simp only [w, show u₂ = 1 - u₀ - u₁ by linarith]; ring1

private noncomputable def c2_lft (e₁ e₂ p₀ : c2_E) (w : ℝ × ℝ) : c2_E :=
 (c2_rn w)⁻¹ • (w.1 • e₁ + w.2 • e₂ + p₀)

private noncomputable def c2_cfn (e₁ e₂ p₀ : c2_E) (q : Fin 3 → ℝ) : c2_E :=
 (q 2 * (c2_rn (q 0, q 1))⁻¹) • (q 0 • e₁ + q 1 • e₂ + p₀)

private lemma c2_lmem {X : Set c2_E} {e₁ e₂ p₀ : c2_E} {w₀ w₁ w₂ : ℝ × ℝ} {s : ℝ}
    (d0 : (w₀.1 - w₁.1) ^ 2 + (w₀.2 - w₁.2) ^ 2 = s ^ 2)
    (d1 : (w₁.1 - w₂.1) ^ 2 + (w₁.2 - w₂.2) ^ 2 = s ^ 2)
    (d2 : (w₂.1 - w₀.1) ^ 2 + (w₂.2 - w₀.2) ^ 2 = s ^ 2)
    (m₀ : c2_lft e₁ e₂ p₀ w₀ ∈ X) (m₁ : c2_lft e₁ e₂ p₀ w₁ ∈ X) (m₂ : c2_lft e₁ e₂ p₀ w₂ ∈ X)
    (h0 : (0 : c2_E) ∈ X) {u₀ u₁ u₂ t : ℝ} (n₀ : 0 ≤ u₀) (n₁ : 0 ≤ u₁) (n₂ : 0 ≤ u₂)
    (hu : u₀ + u₁ + u₂ = 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ (1 + (u₀ * u₁ + u₁ * u₂ + u₂ * u₀) * s ^ 2 / 2)⁻¹) :
    let w := (u₀ * w₀.1 + u₁ * w₁.1 + u₂ * w₂.1, u₀ * w₀.2 + u₁ * w₁.2 + u₂ * w₂.2)
    (t * (c2_rn w)⁻¹) • (w.1 • e₁ + w.2 • e₂ + p₀) ∈ convexHull ℝ X := by
 intro w
 have h1 : ∀ z, 1 ≤ c2_rn z := fun z =>
  Real.one_le_sqrt.mpr (by linarith [sq_nonneg z.1, sq_nonneg z.2])
 have hp : ∀ z, 0 < c2_rn z := fun z => lt_of_lt_of_le zero_lt_one (h1 z)
 have hs : ∀ z, c2_rn z ^ 2 = 1 + z.1 ^ 2 + z.2 ^ 2 := fun _ => Real.sq_sqrt (by positivity)
 set S := u₀ * c2_rn w₀ + u₁ * c2_rn w₁ + u₂ * c2_rn w₂
 have hS : 0 < S := by linarith [le_mul_of_one_le_right n₀ (h1 w₀),
  le_mul_of_one_le_right n₁ (h1 w₁), le_mul_of_one_le_right n₂ (h1 w₂)]
 have hc : ∀ z, c2_rn z ≤ c2_rn w + (c2_rn z ^ 2 - c2_rn w ^ 2) / (2 * c2_rn w) := fun z => by
  have : c2_rn w + (c2_rn z ^ 2 - c2_rn w ^ 2) / (2 * c2_rn w) - c2_rn z =
    (c2_rn z - c2_rn w) ^ 2 / (2 * c2_rn w) := by field_simp [(hp w).ne']; ring1
  linarith [div_nonneg (sq_nonneg (c2_rn z - c2_rn w))
   (mul_pos (by norm_num1 : (0 : ℝ) < 2) (hp w)).le]
 set σ := (u₀ * u₁ + u₁ * u₂ + u₂ * u₀) * s ^ 2; have hσ : 0 ≤ σ := by positivity
 have hSl : S ≤ c2_rn w * (1 + σ / 2) := by
  have hb := barycentric_sq_identity w₀ w₁ w₂ u₀ u₁ u₂ hu; rw [d0, d1, d2] at hb
  have hn : u₀ * (c2_rn w₀ ^ 2 - c2_rn w ^ 2) + u₁ * (c2_rn w₁ ^ 2 - c2_rn w ^ 2) +
      u₂ * (c2_rn w₂ ^ 2 - c2_rn w ^ 2) = σ := by
   simp only [hs, σ]; linear_combination hb - (w.1 ^ 2 + w.2 ^ 2) * hu
  have rw1 : 1 ≤ c2_rn w ^ 2 := by rw [hs]; linarith [sq_nonneg w.1, sq_nonneg w.2]
  have hd : σ / (2 * c2_rn w) ≤ c2_rn w * (σ / 2) :=
   (div_le_iff₀ (mul_pos (by norm_num1) (hp w))).mpr
    ((le_mul_of_one_le_left hσ rw1).trans_eq (by ring1))
  have es : u₀ * ((c2_rn w₀ ^ 2 - c2_rn w ^ 2) / (2 * c2_rn w)) +
      u₁ * ((c2_rn w₁ ^ 2 - c2_rn w ^ 2) / (2 * c2_rn w)) +
      u₂ * ((c2_rn w₂ ^ 2 - c2_rn w ^ 2) / (2 * c2_rn w)) = σ / (2 * c2_rn w) := by
   rw [← hn]; ring1
  linarith [mul_le_mul_of_nonneg_left (hc w₀) n₀, mul_le_mul_of_nonneg_left (hc w₁) n₁,
   mul_le_mul_of_nonneg_left (hc w₂) n₂,
   show u₀ * c2_rn w + u₁ * c2_rn w + u₂ * c2_rn w = c2_rn w by linear_combination c2_rn w * hu]
 have cv := convex_convexHull ℝ X
 set a₀ := u₀ * c2_rn w₀ / S; set a₁ := u₁ * c2_rn w₁ / S; set a₂ := u₂ * c2_rn w₂ / S
 have p0 : 0 ≤ a₀ := div_nonneg (mul_nonneg n₀ (hp w₀).le) hS.le
 have p1 : 0 ≤ a₁ := div_nonneg (mul_nonneg n₁ (hp w₁).le) hS.le
 have p2 : 0 ≤ a₂ := div_nonneg (mul_nonneg n₂ (hp w₂).le) hS.le
 have pa : a₀ + a₁ + a₂ = 1 := by simp only [a₀, a₁, a₂, ← add_div]; exact div_self hS.ne'
 have ha : S⁻¹ • (w.1 • e₁ + w.2 • e₂ + p₀) ∈ convexHull ℝ X := by
  suffices a₀ • c2_lft e₁ e₂ p₀ w₀ + a₁ • c2_lft e₁ e₂ p₀ w₁ + a₂ • c2_lft e₁ e₂ p₀ w₂ ∈
      convexHull ℝ X by
   convert this using 1; simp only [a₀, a₁, a₂, c2_lft, smul_smul, div_eq_mul_inv,
    mul_right_comm _ S⁻¹, mul_inv_cancel_right₀ (hp _).ne']
   ext i; simp only [w, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]; linear_combination -S⁻¹ * p₀ i * hu
  by_cases hz : a₀ + a₁ = 0
  · simpa [show a₀ = 0 by linarith, show a₁ = 0 by linarith, show a₂ = 1 by linarith] using
     subset_convexHull ℝ X m₂
  · have hb : 0 < a₀ + a₁ := lt_of_le_of_ne (by linarith) (Ne.symm hz)
    convert cv (cv (subset_convexHull ℝ X m₀) (subset_convexHull ℝ X m₁) (div_nonneg p0 hb.le)
     (div_nonneg p1 hb.le) (by rw [← add_div]; exact div_self hb.ne')) (subset_convexHull ℝ X m₂)
     hb.le p2 pa using 1
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hb.ne']
 set lm := t * (c2_rn w)⁻¹ * S
 have hlm : lm ≤ 1 := (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right ht1
  (inv_nonneg.mpr (hp w).le)).trans (by rw [← mul_inv, mul_comm]; exact inv_anti₀ hS hSl))
  hS.le).trans_eq (inv_mul_cancel₀ hS.ne')
 convert cv (subset_convexHull ℝ X h0) ha (sub_nonneg.mpr hlm)
  (mul_nonneg (mul_nonneg ht0 (inv_nonneg.mpr (hp w).le)) hS.le) (sub_add_cancel 1 lm) using 1
 rw [smul_zero, zero_add, smul_smul]; congr 1
 rw [mul_assoc _ S S⁻¹, mul_inv_cancel₀ hS.ne', mul_one]

private noncomputable def a2Lin (s : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (s * (p.1 + p.2 / 2), s * (Real.sqrt 3 / 2 * p.2))
  map_add' _ _ := by ext <;> simp <;> ring1
  map_smul' _ _ := by ext <;> simp <;> ring1

private noncomputable def c2_a2I (s : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
 let y := 2 * w.2 / (s * Real.sqrt 3); (w.1 / s - y / 2, y)

private lemma c2_a2_lr {s : ℝ} (hs : 0 < s) :
    Function.LeftInverse (c2_a2I s) (a2Lin s) ∧ Function.RightInverse (c2_a2I s) (a2Lin s) := by
 have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num1)).ne'
 exact ⟨fun p => by ext <;> (simp only [c2_a2I, a2Lin, LinearMap.coe_mk, AddHom.coe_mk]
                             field_simp [hs.ne', h3]; try ring1),
  fun w => by ext <;> (simp only [c2_a2I, a2Lin, LinearMap.coe_mk, AddHom.coe_mk]
                       field_simp [hs.ne', h3]; try ring1)⟩

private lemma c2_det_a2 (s : ℝ) : LinearMap.det (a2Lin s) = Real.sqrt 3 / 2 * s ^ 2 := by
 let B := Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm
 rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]; simp [B, a2Lin, LinearMap.toMatrix_apply]
 ring1

private lemma volume_a2Lin_image {s : ℝ} (hs : 0 < s) (E : Set (ℝ × ℝ)) :
    volume (a2Lin s '' E) = ENNReal.ofReal (Real.sqrt 3 / 2 * s ^ 2) * volume E := by
 rw [Measure.addHaar_image_linearMap, c2_det_a2, abs_of_nonneg (by positivity)]

private noncomputable def c2_a2H {s : ℝ} (hs : 0 < s) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := a2Lin s
  invFun := c2_a2I s
  left_inv := (c2_a2_lr hs).1
  right_inv := (c2_a2_lr hs).2
  continuous_toFun := by simp only [a2Lin]; continuity
  continuous_invFun := by unfold c2_a2I; fun_prop

private def shiftHomeo (a b : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1 + a, p.2 + b)
  invFun p := (p.1 - a, p.2 - b)
  left_inv := fun ⟨_, _⟩ => by ext <;> simp
  right_inv := fun ⟨_, _⟩ => by ext <;> simp
  continuous_toFun := by continuity
  continuous_invFun := by continuity

private lemma c2_a2_sq (s : ℝ) (p : ℝ × ℝ) :
    (a2Lin s p).1 ^ 2 + (a2Lin s p).2 ^ 2 = s ^ 2 * (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) := by
 simp only [a2Lin, LinearMap.coe_mk, AddHom.coe_mk]
 linear_combination s ^ 2 * p.2 ^ 2 / 4 * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num1)

private def stdTriSet (b : Bool) : Set (ℝ × ℝ) :=
  if b then {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ 1 < p.1 + p.2}
  else {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

private noncomputable def c2_tS (s : ℝ) (z : (ℤ × ℤ) × Bool) : Set (ℝ × ℝ) :=
 a2Lin s '' (shiftHomeo z.1.1 z.1.2 '' stdTriSet z.2)

private noncomputable def c2_cS (s : ℝ) (g : ℤ × ℤ) : Set (ℝ × ℝ) :=
 a2Lin s '' (shiftHomeo g.1 g.2 '' (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1))

private def c2_tV (z : (ℤ × ℤ) × Bool) : Fin 3 → ℤ × ℤ :=
 if z.2 then ![(z.1.1 + 1, z.1.2 + 1), (z.1.1 + 1, z.1.2), (z.1.1, z.1.2 + 1)]
 else ![z.1, (z.1.1 + 1, z.1.2), (z.1.1, z.1.2 + 1)]

private def stdBary (b : Bool) (p : ℝ × ℝ) (i : Fin 3) : ℝ :=
  match b, i with
  | true, 0 => p.1 + p.2 - 1 | true, 1 => 1 - p.2 | true, 2 => 1 - p.1
  | false, 0 => 1 - p.1 - p.2 | false, 1 => p.1 | false, 2 => p.2

private lemma isOpen_stdTriSet (b : Bool) : IsOpen (stdTriSet b) := by
 cases b
 · exact (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const
    continuous_snd).inter (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
 · exact (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst
    continuous_const).inter ((isOpen_lt continuous_const continuous_snd).inter ((isOpen_lt
     continuous_snd continuous_const).inter
      (isOpen_lt continuous_const (continuous_fst.add continuous_snd)))))

private lemma c2_tfub (f : ℝ × ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ p in stdTriSet false, f p) =
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ y in Set.Ioo (0 : ℝ) (1 - x), f (x, y) := by
 have hm := (isOpen_stdTriSet false).measurableSet
 rw [← lintegral_indicator hm, Measure.volume_eq_prod, MeasureTheory.lintegral_prod _
  (hf.indicator hm).aemeasurable, ← lintegral_indicator measurableSet_Ioo]
 refine lintegral_congr fun x => ?_; by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
 · rw [Set.indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioo]
   refine lintegral_congr fun y => ?_; by_cases hy : y ∈ Set.Ioo (0 : ℝ) (1 - x)
   · rw [Set.indicator_of_mem (show (x, y) ∈ stdTriSet false from ⟨hx.1, hy.1, by linarith [hy.2]⟩),
      Set.indicator_of_mem hy]
   · rw [Set.indicator_of_notMem fun h : (x, y) ∈ stdTriSet false =>
      hy ⟨h.2.1, by linarith [h.2.2]⟩, Set.indicator_of_notMem hy]
 · simp [Set.indicator_of_notMem hx, show ∀ y, (x, y) ∉ stdTriSet false from
    fun _ h => hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩]

private lemma c2_tsym (f : ℝ × ℝ → ENNReal) :
    (∫⁻ p in stdTriSet true, f p) = ∫⁻ p in stdTriSet false, f (1 - p.1, 1 - p.2) := by
 let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := Homeomorph.toMeasurableEquiv
  { toFun := fun p => (1 - p.1, 1 - p.2), invFun := fun p => (1 - p.1, 1 - p.2)
    left_inv := fun ⟨_, _⟩ => by ext <;> simp, right_inv := fun ⟨_, _⟩ => by ext <;> simp
    continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
 have hm : MeasurePreserving e volume volume :=
  (volume.measurePreserving_sub_left 1).prod (volume.measurePreserving_sub_left 1)
 rw [show stdTriSet true = e '' stdTriSet false by
   ext ⟨x, y⟩; exact ⟨fun h => ⟨(1 - x, 1 - y), ⟨by linarith [h.2.1], by linarith [h.2.2.2.1],
    by linarith [h.2.2.2.2]⟩, by ext <;> simp [e]⟩, fun ⟨⟨a, c⟩, h, he⟩ => by
    have e1 : 1 - a = x := congrArg Prod.fst he; have e2 : 1 - c = y := congrArg Prod.snd he
    change 0 < a ∧ 0 < c ∧ a + c < 1 at h
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩,
  ← hm.setLIntegral_comp_emb e.measurableEmbedding f (stdTriSet false)]; rfl

private lemma c2_ftc {a b : ℝ} (hab : a ≤ b) (F f : ℝ → ℝ) (hf : Continuous f)
    (hn : ∀ t ∈ Set.Ioo a b, 0 ≤ f t) (hd : ∀ t ∈ Set.uIcc a b, HasDerivAt F (f t) t) :
    (∫⁻ t in Set.Ioo a b, ENNReal.ofReal (f t)) = ENNReal.ofReal (F b - F a) := by
 rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
   ((hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)
   ((ae_restrict_mem measurableSet_Ioo).mono hn),
  ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
  intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf.intervalIntegrable a b)]

private lemma volume_stdTriSet (b : Bool) :
    volume (stdTriSet b) = ENNReal.ofReal (1 / 2 : ℝ) := by
 have hf : volume (stdTriSet false) = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [← setLIntegral_one, c2_tfub _ measurable_const, setLIntegral_congr_fun measurableSet_Ioo
    fun x _ => by rw [setLIntegral_one, Real.volume_Ioo, sub_zero],
   c2_ftc zero_le_one (fun t => t - t ^ 2 / 2) (fun t => 1 - t) (by fun_prop)
    (fun _ h => by linarith [h.2]) fun x _ =>
     ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring1)]
  congr 1; norm_num1
 cases b
 · exact hf
 · rw [← setLIntegral_one, c2_tsym, setLIntegral_one, hf]

private lemma lintegral_stdBary_sym (b : Bool) :
    (∫⁻ p in stdTriSet b, ENNReal.ofReal
      (stdBary b p 0 * stdBary b p 1 + stdBary b p 1 * stdBary b p 2 +
        stdBary b p 2 * stdBary b p 0)) = ENNReal.ofReal (1 / 8 : ℝ) := by
 let g : ℝ × ℝ → ℝ := fun p => (1 - p.1 - p.2) * p.1 + p.1 * p.2 + p.2 * (1 - p.1 - p.2)
 have hf : (∫⁻ p in stdTriSet false, ENNReal.ofReal (g p)) = ENNReal.ofReal (1 / 8 : ℝ) := by
  rw [c2_tfub _ (Measurable.ennreal_ofReal (by dsimp [g]; fun_prop)),
   setLIntegral_congr_fun measurableSet_Ioo fun x hx => (c2_ftc (by linarith [hx.2])
    (fun y => (x - x ^ 2) * y + (1 - x) * (y ^ 2 / 2) - y ^ 3 / 3)
    (fun y => g (x, y)) (by dsimp [g]; fun_prop) (fun y hy => by
     dsimp only [g]; exact add_nonneg (add_nonneg (mul_nonneg (by linarith [hy.2]) hx.1.le)
      (mul_nonneg hx.1.le hy.1.le)) (mul_nonneg hy.1.le (by linarith [hy.2])))
    fun y _ => ((((hasDerivAt_id y).const_mul (x - x ^ 2)).add
     (((hasDerivAt_pow 2 y).div_const 2).const_mul (1 - x))).sub
      ((hasDerivAt_pow 3 y).div_const 3)).congr_deriv (by dsimp [g]; ring1)).trans
     (congrArg ENNReal.ofReal (show _ = (1 - x) ^ 3 / 6 + x * (1 - x) ^ 2 by ring1)),
   c2_ftc zero_le_one (fun t => -(1 - t) ^ 4 / 24 + t ^ 2 / 2 - 2 * t ^ 3 / 3 + t ^ 4 / 4)
    (fun t => (1 - t) ^ 3 / 6 + t * (1 - t) ^ 2) (by fun_prop)
    (fun t ht => add_nonneg (div_nonneg (pow_nonneg (by linarith [ht.2]) 3) (by norm_num1))
     (mul_nonneg ht.1.le (sq_nonneg _))) fun t _ =>
     (((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 4).neg.div_const 24).add
      ((hasDerivAt_pow 2 t).div_const 2)).sub (((hasDerivAt_pow 3 t).const_mul 2).div_const 3)).add
       ((hasDerivAt_pow 4 t).div_const 4)).congr_deriv (by simp; ring1)]
  congr 1; norm_num1
 cases b
 · simpa [stdBary, g] using hf
 · rw [c2_tsym]; exact (setLIntegral_congr_fun (isOpen_stdTriSet false).measurableSet fun p _ =>
    congrArg ENNReal.ofReal (by dsimp only [stdBary, g]; ring1)).trans hf

private lemma c2_tdef {s : ℝ} (hs : 0 < s) (z : (ℤ × ℤ) × Bool) {X : Set c2_E} {e₁ e₂ p₀ : c2_E}
    (ho : Orthonormal ℝ ![e₁, e₂, p₀])
    (hv : ∀ k : Fin 3, c2_lft e₁ e₂ p₀ (a2Lin s ((c2_tV z k).1, (c2_tV z k).2)) ∈ X)
    (h0 : (0 : c2_E) ∈ X) (U : Set (ℝ × ℝ)) :
    volume ((c2_cfn e₁ e₂ p₀ '' {q | (q 0, q 1) ∈ U ∩ c2_tS s z ∧ 0 < q 2 ∧ q 2 < 1}) \
      convexHull ℝ X) ≤ ENNReal.ofReal (s ^ 2 / 8 * (Real.sqrt 3 / 4 * s ^ 2)) := by
 let sh := shiftHomeo z.1.1 z.1.2
 let sb (p : ℝ × ℝ) := stdBary z.2 p 0 * stdBary z.2 p 1 + stdBary z.2 p 1 * stdBary z.2 p 2 +
  stdBary z.2 p 2 * stdBary z.2 p 0
 let sg (w : ℝ × ℝ) := sb (sh.symm (c2_a2I s w))
 let aF (w : ℝ × ℝ) := (1 + max 0 (sg w) * s ^ 2 / 2)⁻¹
 have hb : ∀ p ∈ stdTriSet z.2, 0 ≤ stdBary z.2 p 0 ∧ 0 ≤ stdBary z.2 p 1 ∧
     0 ≤ stdBary z.2 p 2 ∧ stdBary z.2 p 0 + stdBary z.2 p 1 + stdBary z.2 p 2 = 1 := fun p hp => by
  cases k : z.2 <;> simp only [stdTriSet, k, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
   stdBary] at hp ⊢ <;> exact ⟨by linarith, by linarith, by linarith, by ring1⟩
 have hsb : (c2_cfn e₁ e₂ p₀ '' {q | (q 0, q 1) ∈ U ∩ c2_tS s z ∧ 0 < q 2 ∧ q 2 < 1}) \
     convexHull ℝ X ⊆ c2_cfn e₁ e₂ p₀ '' {q | (q 0, q 1) ∈ c2_tS s z ∧ aF (q 0, q 1) < q 2 ∧
      q 2 < 1} := by
  rintro _ ⟨⟨q, ⟨⟨_, hq⟩, q0, q1⟩, rfl⟩, hn⟩
  refine ⟨q, ⟨hq, lt_of_not_ge fun hl => hn ?_, q1⟩, rfl⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, hpw⟩ := hq
  have hi : sh.symm (c2_a2I s (q 0, q 1)) = p := by rw [← hpw, (c2_a2_lr hs).1, sh.symm_apply_apply]
  let v (k : Fin 3) := a2Lin s ((c2_tV z k).1, (c2_tV z k).2)
  have hd : ∀ j k : Fin 3, j ≠ k → ((v j).1 - (v k).1) ^ 2 + ((v j).2 - (v k).2) ^ 2 = s ^ 2 :=
   fun j k hjk => by
    rw [show (v j).1 - (v k).1 = (a2Lin s ((c2_tV z j).1 - (c2_tV z k).1,
      (c2_tV z j).2 - (c2_tV z k).2)).1 by simp [v, a2Lin]; ring1,
     show (v j).2 - (v k).2 = (a2Lin s ((c2_tV z j).1 - (c2_tV z k).1,
      (c2_tV z j).2 - (c2_tV z k).2)).2 by simp [v, a2Lin]; ring1, c2_a2_sq]
    cases k0 : z.2 <;> fin_cases j <;> fin_cases k <;>
     first | exact (hjk rfl).elim | simp [c2_tV, k0, vec3_two]
  obtain ⟨u0, u1, u2, us⟩ := hb p hp
  have hc : (stdBary z.2 p 0 * (v 0).1 + stdBary z.2 p 1 * (v 1).1 + stdBary z.2 p 2 * (v 2).1,
      stdBary z.2 p 0 * (v 0).2 + stdBary z.2 p 1 * (v 1).2 + stdBary z.2 p 2 * (v 2).2) =
      (q 0, q 1) := by
   rw [← hpw]; cases k0 : z.2 <;>
    (ext <;> simp [shiftHomeo, v, stdBary, c2_tV, k0, a2Lin, vec3_two] <;> ring1)
  have nn : 0 ≤ sb p := by dsimp only [sb]; positivity
  have hl' : q 2 ≤ (1 + sb p * s ^ 2 / 2)⁻¹ := by
   simpa only [aF, sg, hi, max_eq_right nn] using hl
  have hm := c2_lmem (hd 0 1 (by omega)) (hd 1 2 (by omega)) (hd 2 0 (by omega)) (hv 0) (hv 1)
   (hv 2) h0 u0 u1 u2 us q0.le hl'
  have h1 := congrArg Prod.fst hc; have h2 := congrArg Prod.snd hc
  dsimp only at h1 h2; dsimp only [c2_cfn]; rwa [h1, h2] at hm
 have hSt := (isOpen_stdTriSet z.2).measurableSet
 have hmz := ((c2_a2H hs).isOpenMap _ (sh.isOpenMap _ (isOpen_stdTriSet z.2))).measurableSet
 have hsm : Measurable sg := by
  cases k : z.2 <;> (simp only [sg, sb, sh, shiftHomeo, c2_a2I, k, stdBary]; fun_prop)
 have nsg : ∀ w, 0 ≤ max 0 (sg w) * s ^ 2 / 2 := fun _ => by positivity
 have hvr : volume (c2_cfn e₁ e₂ p₀ ''
     {q | (q 0, q 1) ∈ c2_tS s z ∧ aF (q 0, q 1) < q 2 ∧ q 2 < 1}) = _ :=
  volume_frameGnomCone_region e₁ e₂ p₀ ho (c2_tS s z) hmz aF (fun _ => 1)
   (by dsimp only [aF]; fun_prop) measurable_const (fun _ _ => by dsimp only [aF]; positivity)
   fun w _ => inv_le_one_of_one_le₀ (by linarith [nsg w])
 refine (measure_mono hsb).trans (hvr.le.trans
  ((setLIntegral_mono (g := fun w => ENNReal.ofReal (s ^ 2 / 2 * max 0 (sg w)))
   (Measurable.ennreal_ofReal (by fun_prop)) fun w _ => ENNReal.ofReal_le_ofReal ?_).trans ?_))
 · set δ := max 0 (sg w) * s ^ 2 / 2; have hδ : 0 ≤ δ := by positivity
   have h1 : 1 - 3 * δ ≤ (1 + δ)⁻¹ ^ 3 := by
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    linarith [show 0 ≤ δ ^ 2 * (6 + 8 * δ + 3 * δ ^ 2) by positivity]
   have p1 : (1 + δ)⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
   have hde : δ = s ^ 2 / 2 * max 0 (sg w) := by simp only [δ]; ring1
   exact (mul_le_of_le_one_right (by linarith) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀
    (Real.one_le_sqrt.mpr (by linarith [sq_nonneg w.1, sq_nonneg w.2]))))).trans (by linarith)
 · refine le_of_eq ?_
   let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (a2Lin s).toContinuousLinearMap
   have hS2 := sh.toMeasurableEquiv.measurableEmbedding.measurableSet_image' hSt
   change (∫⁻ w in L '' (sh.toMeasurableEquiv '' stdTriSet z.2), _) = _
   rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS2
     (fun _ _ => L.hasFDerivAt.hasFDerivWithinAt) (c2_a2_lr hs).1.injective.injOn,
    setLIntegral_congr_fun hS2 fun _ _ => by
     change ENNReal.ofReal |LinearMap.det (a2Lin s)| * _ = _
     rw [c2_det_a2, abs_of_nonneg (by positivity)],
    lintegral_const_mul _ (Measurable.ennreal_ofReal (by dsimp [L]; fun_prop))]
   have hm : MeasurePreserving sh.toMeasurableEquiv volume volume :=
    (measurePreserving_add_right volume (z.1.1 : ℝ)).prod
     (measurePreserving_add_right volume (z.1.2 : ℝ))
   rw [← hm.setLIntegral_comp_emb sh.toMeasurableEquiv.measurableEmbedding _ (stdTriSet z.2),
    setLIntegral_congr_fun hSt fun p hp => by
     obtain ⟨u0, u1, u2, -⟩ := hb p hp
     have hi : sg (L (sh.toMeasurableEquiv p)) = sb p := by
      change sb (sh.symm (c2_a2I s (a2Lin s (sh p)))) = sb p
      rw [(c2_a2_lr hs).1, sh.symm_apply_apply]
     rw [hi, max_eq_right (by dsimp only [sb]; positivity), ENNReal.ofReal_mul (by positivity)],
    lintegral_const_mul _ (by
     cases k : z.2 <;> exact Measurable.ennreal_ofReal (by simp only [sb, k, stdBary]; fun_prop)),
    lintegral_stdBary_sym, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring1

private def crossVec (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private lemma crossVec_orth_and_norm (a b : EuclideanSpace ℝ (Fin 3))
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℝ a b = 0) :
    Orthonormal ℝ ![b, crossVec a b, a] := by
 have hs : ∀ x : c2_E, ‖x‖ = 1 → x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := fun x hx => by
  have := congrArg (· ^ 2) hx; rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at this
  simpa [Fin.sum_univ_three] using this
 have hd : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]
   using hab
 have hc : ‖crossVec a b‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [show (crossVec a b) 0 ^ 2 + (crossVec a b) 1 ^ 2 + (crossVec a b) 2 ^ 2 =
   (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) -
    (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 by
   change (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
     (a 0 * b 1 - a 1 * b 0) ^ 2 = _; ring1, hs a ha, hs b hb, hd]; simp
 have h1 : inner ℝ b (crossVec a b) = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, crossVec]
  change (a 1 * b 2 - a 2 * b 1) * b 0 + (a 2 * b 0 - a 0 * b 2) * b 1 +
   (a 0 * b 1 - a 1 * b 0) * b 2 = 0; ring1
 have h2 : inner ℝ a (crossVec a b) = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, crossVec]
  change (a 1 * b 2 - a 2 * b 1) * a 0 + (a 2 * b 0 - a 0 * b 2) * a 1 +
   (a 0 * b 1 - a 1 * b 0) * a 2 = 0; ring1
 refine ⟨fun i => by fin_cases i <;> assumption, fun {i j} h => ?_⟩
 fin_cases i <;> fin_cases j <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
  vec3_two] <;> first | exact (h rfl).elim | assumption | (rw [real_inner_comm]; assumption)

private noncomputable def exists_unit_perp (p₀ : EuclideanSpace ℝ (Fin 3)) (hp : ‖p₀‖ = 1) :
    {e₁ : EuclideanSpace ℝ (Fin 3) // Orthonormal ℝ ![e₁, crossVec p₀ e₁, p₀]} :=
 let r : c2_E := (WithLp.equiv 2 (Fin 3 → ℝ)).symm <|
  if p₀ 0 ^ 2 + p₀ 1 ^ 2 = 0 then ![1, 0, 0] else ![-p₀ 1, p₀ 0, 0]
 ⟨‖r‖⁻¹ • r, by
  have hp0 : inner ℝ p₀ r = 0 := by
   by_cases h : p₀ 0 ^ 2 + p₀ 1 ^ 2 = 0
   · have p00 : p₀ 0 = 0 := by by_contra g; linarith [sq_pos_of_ne_zero g, sq_nonneg (p₀ 1)]
     simp only [r, if_pos h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]; simp [p00]
   · simp only [r, h, ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]; change -p₀ 1 * p₀ 0 + p₀ 0 * p₀ 1 + 0 * p₀ 2 = 0; ring1
  have hn : r ≠ 0 := fun e => by
   have e0 := congrArg (fun x : c2_E => x 0) e; have e1 := congrArg (fun x : c2_E => x 1) e
   by_cases h : p₀ 0 ^ 2 + p₀ 1 ^ 2 = 0
   · simp [r, h] at e0
   · simp only [r, h, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply] at e0 e1
     change -p₀ 1 = 0 at e0; change p₀ 0 = 0 at e1
     exact h (by rw [e1, show p₀ 1 = 0 by linarith]; norm_num1)
  exact crossVec_orth_and_norm p₀ _ hp (by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr
   hn)]) (by simp [inner_smul_right, hp0])⟩

private lemma c2_icard (n : ℕ) : ∃ T : Finset c2_E, IsInscribedPointSet n T := by
 let pt (m : ℕ) : c2_E := WithLp.toLp 2 ![(1 - (m : ℝ) ^ 2) / (1 + m ^ 2), 2 * m / (1 + m ^ 2), 0]
 refine ⟨(Finset.range n).image pt, by rw [Finset.card_image_of_injective _ fun a b h =>
  Nat.cast_injective (R := ℝ) (by
   have := (div_eq_div_iff (by positivity) (by positivity)).mp (congrArg (fun x : c2_E => x 0) h)
   rw [← Real.sqrt_sq (Nat.cast_nonneg a), ← Real.sqrt_sq (Nat.cast_nonneg b)]
   exact congrArg Real.sqrt (by linarith)), Finset.card_range], fun x hx => ?_⟩
 obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hx; rw [EuclideanSpace.norm_eq]
 simpa [pt, Fin.sum_univ_three] using show ((1 - (m : ℝ) ^ 2) / (1 + m ^ 2)) ^ 2 +
  (2 * m / (1 + m ^ 2)) ^ 2 + 0 ^ 2 = 1 by
   field_simp [show (1 : ℝ) + m ^ 2 ≠ 0 by positivity]; ring1

private lemma pad_inscribed_to_card {T₀ : Finset (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
    (hcard : T₀.card ≤ n) (hsph : ∀ x ∈ T₀, ‖x‖ = 1) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 3)), T₀ ⊆ T ∧ IsInscribedPointSet n T := by
 classical obtain ⟨U, uc, us⟩ := c2_icard n
 obtain ⟨W, hW, wc⟩ := Finset.exists_subset_card_eq
  (show n - T₀.card ≤ (U \ T₀).card by have := Finset.le_card_sdiff T₀ U; omega)
 refine ⟨T₀ ∪ W, Finset.subset_union_left, ?_, fun x hx =>
  (Finset.mem_union.mp hx).elim (hsph x) fun h => us x (Finset.mem_sdiff.mp (hW h)).1⟩
 rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ a b =>
  (Finset.mem_sdiff.mp (hW b)).2 a), wc]; omega

private lemma c2_net {d : ℝ} (dp : 0 < d) :
    ∃ F : Finset c2_E, F.Nonempty ∧ (∀ p ∈ F, ‖p‖ = 1) ∧
      (∀ p ∈ F, ∀ q ∈ F, p ≠ q → d ≤ ‖p - q‖) ∧
      ∀ z : c2_E, ‖z‖ = 1 → ∃ p ∈ F, ‖z - p‖ ≤ 2 * d := by
 classical
 obtain ⟨G, Gs, hGf, Gc⟩ := (isCompact_sphere (0 : c2_E) 1).elim_finite_subcover_image
  (fun x (_ : x ∈ Metric.sphere (0 : c2_E) 1) => Metric.isOpen_ball (x := x) (ε := d))
  fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self dp)
 let ok (F : Finset c2_E) := ∀ p ∈ F, ∀ q ∈ F, p ≠ q → d ≤ ‖p - q‖
 obtain ⟨F, hF, mx⟩ := Finset.exists_max_image (hGf.toFinset.powerset.filter ok) Finset.card
  ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp [ok]⟩⟩
 obtain ⟨FG, Fo⟩ := Finset.mem_filter.mp hF; rw [Finset.mem_powerset] at FG
 have cv : ∀ z : c2_E, ‖z‖ = 1 → ∃ p ∈ F, ‖z - p‖ ≤ 2 * d := fun z hz => by
  obtain ⟨g, gG, zg⟩ := Set.mem_iUnion₂.mp (Gc (show z ∈ Metric.sphere 0 1 by simp [hz]))
  rw [Metric.mem_ball, dist_eq_norm] at zg; have gM : g ∈ hGf.toFinset := hGf.mem_toFinset.mpr gG
  have ⟨p, hp, gp⟩ : ∃ p ∈ F, ‖g - p‖ ≤ d := by
   by_cases m : g ∈ F
   · exact ⟨g, m, by simpa using dp.le⟩
   by_contra h; refine not_lt_of_ge (mx (insert g F) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨gM, FG⟩), fun a ha b hb ab => ?_⟩))
    (by rw [Finset.card_insert_of_notMem m]; omega)
   rcases Finset.mem_insert.mp ha with ha | ha <;> rcases Finset.mem_insert.mp hb with hb | hb
   · exact (ab (ha.trans hb.symm)).elim
   · exact ha ▸ le_of_not_gt fun l => h ⟨b, hb, l.le⟩
   · exact hb ▸ norm_sub_rev g a ▸ le_of_not_gt fun l => h ⟨a, ha, l.le⟩
   · exact Fo a ha b hb ab
  exact ⟨p, hp, (by simpa using norm_add_le (z - g) (g - p) : ‖z - p‖ ≤ _).trans (by linarith)⟩
 obtain ⟨p0, hp0, -⟩ := cv (WithLp.toLp 2 ![1, 0, 0])
  (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three])
 exact ⟨F, ⟨p0, hp0⟩, fun p hp => by simpa using Gs (hGf.mem_toFinset.mp (FG hp)), Fo, cv⟩

private lemma c2_gnull {s : ℝ} (hs : 0 < s) :
    ∃ G : Set (ℝ × ℝ), MeasurableSet G ∧ volume G = 0 ∧ ∀ w, w ∉ G →
      ∃ k : Bool, w ∈ c2_tS s ((Int.floor (c2_a2I s w).1, Int.floor (c2_a2I s w).2), k) := by
 let L (c : ℝ) : Set (ℝ × ℝ) := ⋃ m : ℤ, {p | p.2 + c * p.1 = m}
 have hL : ∀ c, MeasurableSet (L c) ∧ volume (L c) = 0 := fun c =>
  ⟨.iUnion fun _ => (isClosed_eq (by fun_prop) continuous_const).measurableSet,
   measure_iUnion_null fun m => by
    let f : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ :=
     { toFun := fun p => (p.1, p.2 - c * p.1), map_add' := fun _ _ => Prod.ext rfl (by dsimp; ring1)
       map_smul' := fun _ _ => Prod.ext rfl (by dsimp; ring1) }
    rw [show {p : ℝ × ℝ | p.2 + c * p.1 = m} = f '' (Set.univ ×ˢ {(m : ℝ)}) by
      ext ⟨x, y⟩; exact ⟨fun h => ⟨(x, m), by simp, Prod.ext rfl (by
       change y + c * x = m at h; dsimp [f]; linarith)⟩, fun ⟨⟨_, _⟩, h, e⟩ => by
       have := congrArg Prod.fst e; have := congrArg Prod.snd e; simp [f] at *; linarith⟩,
     Measure.addHaar_image_linearMap, Measure.volume_eq_prod, Measure.prod_prod,
     Real.volume_singleton, mul_zero, mul_zero]⟩
 let Lx : Set (ℝ × ℝ) := ⋃ m : ℤ, {(m : ℝ)} ×ˢ Set.univ
 have hx : MeasurableSet Lx ∧ volume Lx = 0 :=
  ⟨.iUnion fun _ => isClosed_singleton.measurableSet.prod .univ, measure_iUnion_null fun _ => by
   rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]⟩
 refine ⟨a2Lin s '' (Lx ∪ L 0 ∪ L 1), (c2_a2H hs).toMeasurableEquiv.measurableEmbedding
   |>.measurableSet_image' ((hx.1.union (hL 0).1).union (hL 1).1),
  by rw [volume_a2Lin_image hs, measure_union_null (measure_union_null hx.2 (hL 0).2) (hL 1).2,
      mul_zero], fun w hn => ?_⟩
 set r := c2_a2I s w; have rw' := (c2_a2_lr hs).2 w
 set a := Int.floor r.1; set b := Int.floor r.2; set x := r.1 - a; set y := r.2 - b
 have x0 : 0 < x := lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le _)) fun h =>
  hn ⟨r, Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨a, by simp; linarith⟩)), rw'⟩
 have y0 : 0 < y := lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le _)) fun h =>
  hn ⟨r, Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨b, by change r.2 + _ = _; linarith⟩)), rw'⟩
 have xy : x + y ≠ 1 := fun h => hn ⟨r, Or.inr (Set.mem_iUnion.mpr
  ⟨a + b + 1, by change r.2 + 1 * r.1 = _; push_cast; linarith⟩), rw'⟩
 refine ⟨if x + y < 1 then false else true, r, ⟨(x, y), ?_, by ext <;> simp [shiftHomeo, x, y]⟩,
  rw'⟩
 split_ifs with h
 · exact ⟨x0, y0, h⟩
 exact ⟨x0, sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _), y0,
  sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _), lt_of_le_of_ne (le_of_not_gt h) xy.symm⟩

private lemma c2_pack {s : ℝ} (hs : 0 < s) :
    (∀ z k {w₀ w}, w₀ ∈ closure (c2_tS s z) → w ∈ c2_cS s (c2_tV z k) →
      (w.1 - w₀.1) ^ 2 + (w.2 - w₀.2) ^ 2 ≤ (4 * s) ^ 2) ∧
    (∀ z {w₀ w}, w₀ ∈ closure (c2_tS s z) → w ∈ c2_tS s z →
      (w.1 - w₀.1) ^ 2 + (w.2 - w₀.2) ^ 2 ≤ (4 * s) ^ 2) ∧
    (∀ {W : Set (ℝ × ℝ)}, volume W ≠ ⊤ →
      (∀ S : Finset (ℤ × ℤ), (∀ g ∈ S, c2_cS s g ⊆ W) →
        (S.card : ℝ) * (Real.sqrt 3 / 2 * s ^ 2) ≤ (volume W).toReal) ∧
      (∀ S : Finset ((ℤ × ℤ) × Bool), (∀ z ∈ S, c2_tS s z ⊆ W) →
        (S.card : ℝ) * (Real.sqrt 3 / 4 * s ^ 2) ≤ (volume W).toReal)) := by
 have bx : ∀ {b p}, p ∈ stdTriSet b → 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 := fun {b _} h => by
  cases b; exacts [⟨h.1, by linarith [h.2.1, h.2.2], h.2.1, by linarith [h.1, h.2.2]⟩,
   ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩]
 have bd : ∀ a b : ℝ × ℝ, |a.1 - b.1| ≤ 2 → |a.2 - b.2| ≤ 2 →
     ((a2Lin s a).1 - (a2Lin s b).1) ^ 2 + ((a2Lin s a).2 - (a2Lin s b).2) ^ 2 ≤ (4 * s) ^ 2 :=
  fun a b h1 h2 => by
   have := c2_a2_sq s (a.1 - b.1, a.2 - b.2)
   rw [show (a2Lin s (a.1 - b.1, a.2 - b.2)).1 = (a2Lin s a).1 - (a2Lin s b).1 by
     simp [a2Lin]; ring1,
    show (a2Lin s (a.1 - b.1, a.2 - b.2)).2 = (a2Lin s a).2 - (a2Lin s b).2 by
     simp [a2Lin]; ring1] at this
   rw [this, show (4 * s) ^ 2 = s ^ 2 * 16 by ring1]; exact mul_le_mul_of_nonneg_left
    (by linarith [sq_abs (a.1 - b.1) ▸ pow_le_pow_left₀ (abs_nonneg _) h1 2,
     sq_abs (a.2 - b.2) ▸ pow_le_pow_left₀ (abs_nonneg _) h2 2,
     sq_nonneg (a.1 - b.1 - (a.2 - b.2))]) (sq_nonneg s)
 have cl : ∀ z {w₀}, w₀ ∈ closure (c2_tS s z) → ∃ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
     w₀ = a2Lin s (p.1 + z.1.1, p.2 + z.1.2) := fun z {_} hw =>
  by obtain ⟨p, hp, rfl⟩ := closure_minimal (by
       rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; obtain ⟨a, b, c, d⟩ := bx hp
       exact ⟨p, ⟨⟨a.le, b.le⟩, c.le, d.le⟩, rfl⟩)
      (((shiftHomeo z.1.1 z.1.2).trans (c2_a2H hs)).isClosedMap _ (isClosed_Icc.prod isClosed_Icc))
      hw; exact ⟨p, hp, rfl⟩
 have it : ∀ {a b : ℤ} {x y : ℝ}, 0 < x → x < 1 → 0 < y → y < 1 → x + a = y + b → a = b :=
  fun {a b _ _} x1 x2 y1 y2 e => sub_eq_zero.mp <| Int.abs_lt_one_iff.mp <| by
   exact_mod_cast (show |((a - b : ℤ) : ℝ)| < 1 by rw [Int.cast_sub, abs_lt]; constructor <;>
    linarith)
 have pk : ∀ {α} (F : α → Set (ℝ × ℝ)) {c}, 0 ≤ c → Pairwise (fun x y => Disjoint (F x) (F y)) →
     (∀ x, MeasurableSet (F x)) → (∀ x, volume (F x) = ENNReal.ofReal c) → ∀ {W}, volume W ≠ ⊤ →
     ∀ S : Finset α, (∀ x ∈ S, F x ⊆ W) → (S.card : ℝ) * c ≤ (volume W).toReal :=
  fun {_} F {c} hc hd hm hv {W} hW S hS => by
   have hl : (∑ x ∈ S, volume (F x)) ≤ volume W := by
    rw [← measure_biUnion_finset (fun _ _ _ _ h => hd h) fun x _ => hm x]
    exact measure_mono (Set.iUnion₂_subset hS)
   simp_rw [hv] at hl; rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hl
   have ht := ENNReal.toReal_mono hW hl
   rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hc)] at ht
 have sv : ∀ (g : ℤ × ℤ) E, volume (a2Lin s '' (shiftHomeo g.1 g.2 '' E)) =
     ENNReal.ofReal (Real.sqrt 3 / 2 * s ^ 2) * volume E := fun g E => by
  rw [volume_a2Lin_image hs]; congr 1
  exact mp_image_eq (f := (shiftHomeo g.1 g.2).toMeasurableEquiv)
   ((measurePreserving_add_right volume (g.1 : ℝ)).prod
    (measurePreserving_add_right volume (g.2 : ℝ)))
   (shiftHomeo g.1 g.2).toMeasurableEquiv.measurableEmbedding E
 refine ⟨fun z k {_ _} w0 h => ?_, fun z {_ _} w0 h => ?_, fun {_} hW => ⟨?_, ?_⟩⟩
 · obtain ⟨_, ⟨q, ⟨qu, qv⟩, rfl⟩, rfl⟩ := h; obtain ⟨p, ⟨p1, p2⟩, rfl⟩ := cl z w0
   cases kb : z.2 <;> fin_cases k <;> (refine bd _ _ (abs_le.mpr ?_) (abs_le.mpr ?_) <;>
    (simp [shiftHomeo, c2_tV, kb, vec3_two]; constructor <;>
     linarith [p1.1, p1.2, p2.1, p2.2, qu.1, qu.2, qv.1, qv.2]))
 · obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := h; obtain ⟨p, ⟨p1, p2⟩, rfl⟩ := cl z w0
   obtain ⟨a, b, c, d⟩ := bx hq
   exact bd _ _ (abs_le.mpr ⟨by dsimp [shiftHomeo]; linarith [p1.2],
    by dsimp [shiftHomeo]; linarith [p1.1]⟩) (abs_le.mpr ⟨by dsimp [shiftHomeo]; linarith [p2.2],
    by dsimp [shiftHomeo]; linarith [p2.1]⟩)
 · refine pk (c2_cS s) (by positivity) (fun a b h => Set.disjoint_left.mpr ?_)
    (fun g => ((c2_a2H hs).isOpenMap _ ((shiftHomeo g.1 g.2).isOpenMap _
     (isOpen_Ioo.prod isOpen_Ioo))).measurableSet)
    (fun _ => by rw [c2_cS, sv, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]; simp)
    hW
   rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, e⟩
   have e' := ((c2_a2_lr hs).1.injective e).symm
   exact h (Prod.ext (it hp.1.1 hp.1.2 hq.1.1 hq.1.2 (congrArg Prod.fst e'))
    (it hp.2.1 hp.2.2 hq.2.1 hq.2.2 (congrArg Prod.snd e')))
 · refine pk (c2_tS s) (by positivity) (fun a b h => Set.disjoint_left.mpr ?_)
    (fun z => ((c2_a2H hs).isOpenMap _ ((shiftHomeo z.1.1 z.1.2).isOpenMap _
     (isOpen_stdTriSet z.2))).measurableSet)
    (fun _ => by rw [c2_tS, sv, volume_stdTriSet, ← ENNReal.ofReal_mul (by positivity)]
                 congr 1; ring1) hW
   rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, e⟩
   have e' := ((c2_a2_lr hs).1.injective e).symm
   obtain ⟨a1, a2, a3, a4⟩ := bx hp; obtain ⟨b1, b2, b3, b4⟩ := bx hq
   have g1 := it a1 a2 b1 b2 (congrArg Prod.fst e')
   have g2 := it a3 a4 b3 b4 (congrArg Prod.snd e')
   obtain rfl : p = q := Prod.ext
    (by have h1 := congrArg Prod.fst e'; change p.1 + a.1.1 = q.1 + b.1.1 at h1; rw [g1] at h1
        linarith)
    (by have h2 := congrArg Prod.snd e'; change p.2 + a.1.2 = q.2 + b.1.2 at h2; rw [g2] at h2
        linarith)
   refine h (Prod.ext (Prod.ext g1 g2) ?_)
   cases k1 : a.2 <;> cases k2 : b.2 <;> try rfl
   all_goals simp only [stdTriSet, k1, k2, Bool.false_eq_true, ↓reduceIte,
    Set.mem_ofPred_eq] at hp hq; linarith

private lemma c2_lu {e₁ e₂ p₀ : c2_E} (ho : Orthonormal ℝ ![e₁, e₂, p₀]) (w : ℝ × ℝ) :
    ‖c2_lft e₁ e₂ p₀ w‖ = 1 := by
 have l := (onb_lin ho w.1 w.2 1).2.2.2; simp only [one_smul] at l
 have p : 0 < c2_rn w := Real.sqrt_pos.mpr (by positivity)
 rw [c2_lft, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.le), ← Real.sqrt_sq (norm_nonneg _),
  l, show w.1 ^ 2 + w.2 ^ 2 + 1 ^ 2 = 1 + w.1 ^ 2 + w.2 ^ 2 by ring1]
 exact inv_mul_cancel₀ p.ne'

private lemma c2_vor {d : ℝ} (dp : 0 < d) (d40 : d ≤ 1 / 40) :
    ∃ (m : ℕ) (e₁ e₂ p₀ : Fin m → c2_E) (Ω : Fin m → Set (ℝ × ℝ)),
      (∀ P, Orthonormal ℝ ![e₁ P, e₂ P, p₀ P] ∧ IsOpen (Ω P) ∧ Convex ℝ (Ω P) ∧
        (∀ {w : ℝ × ℝ}, w.1 ^ 2 + w.2 ^ 2 ≤ (d / 16) ^ 2 → w ∈ Ω P) ∧
        (∀ {w : ℝ × ℝ}, w ∈ Ω P → w.1 ^ 2 + w.2 ^ 2 ≤ 36 * d ^ 2)) ∧
      Pairwise (fun P Q => Disjoint
        (c2_cfn (e₁ P) (e₂ P) (p₀ P) '' {q | (q 0, q 1) ∈ Ω P ∧ 0 < q 2 ∧ q 2 < 1})
        (c2_cfn (e₁ Q) (e₂ Q) (p₀ Q) '' {q | (q 0, q 1) ∈ Ω Q ∧ 0 < q 2 ∧ q 2 < 1})) ∧
      volume (Metric.ball (0 : c2_E) 1 \ ⋃ P,
        c2_cfn (e₁ P) (e₂ P) (p₀ P) '' {q | (q 0, q 1) ∈ Ω P ∧ 0 < q 2 ∧ q 2 < 1}) = 0 := by
 classical
 obtain ⟨F, Fne, Fu, Fsep, Fcov⟩ := c2_net dp
 let eqv := F.equivFin.symm
 have : Nonempty (Fin F.card) := ⟨F.equivFin ⟨Fne.choose, Fne.choose_spec⟩⟩
 let p₀ (P : Fin F.card) : c2_E := (eqv P).1
 have pu : ∀ P, ‖p₀ P‖ = 1 := fun P => Fu _ (eqv P).2
 have psep : ∀ P Q, P ≠ Q → d / 4 ≤ ‖p₀ P - p₀ Q‖ := fun P Q h =>
  (by linarith : d / 4 ≤ d).trans (Fsep _ (eqv P).2 _ (eqv Q).2 (Subtype.coe_ne_coe.mpr
   (eqv.injective.ne h)))
 have pcov : ∀ z : c2_E, ‖z‖ = 1 → ∃ P, ‖z - p₀ P‖ ≤ 3 * d := fun z hz =>
  let ⟨p, hp, h⟩ := Fcov z hz; ⟨eqv.symm ⟨p, hp⟩, by simpa [p₀] using h.trans (by linarith)⟩
 let e₁ (P : Fin F.card) : c2_E := (exists_unit_perp (p₀ P) (pu P)).1
 let e₂ (P : Fin F.card) : c2_E := crossVec (p₀ P) (e₁ P)
 have ho : ∀ P, Orthonormal ℝ ![e₁ P, e₂ P, p₀ P] := fun P => (exists_unit_perp _ (pu P)).2
 have lu : ∀ P w, ‖c2_lft (e₁ P) (e₂ P) (p₀ P) w‖ = 1 := fun P => c2_lu (ho P)
 let Ω (P : Fin F.card) : Set (ℝ × ℝ) :=
  {w | ∀ Q ≠ P, inner ℝ (w.1 • e₁ P + w.2 • e₂ P + p₀ P) (p₀ Q - p₀ P) < 0}
 have Ωo : ∀ P, IsOpen (Ω P) := fun P => by
  simpa only [Ω, Set.ofPred_forall] using isOpen_iInter_of_finite fun Q =>
   isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
 have Ωc : ∀ P, Convex ℝ (Ω P) := fun P a ha b hb u v hu hv huv Q hQ => by
  rw [show ((u • a + v • b).1 • e₁ P + (u • a + v • b).2 • e₂ P + p₀ P) =
   u • (a.1 • e₁ P + a.2 • e₂ P + p₀ P) + v • (b.1 • e₁ P + b.2 • e₂ P + p₀ P) by
    ext i; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, WithLp.ofLp_add,
     WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination p₀ P i * huv.symm, inner_add_left, inner_smul_left, inner_smul_left]
  rcases eq_or_lt_of_le hu with rfl | u0
  · simp [show v = 1 by linarith, hb Q hQ]
  · simp only [RCLike.conj_to_real]
    linarith [mul_neg_of_pos_of_neg u0 (ha Q hQ), mul_nonpos_of_nonneg_of_nonpos hv (hb Q hQ).le]
 have Ωi : ∀ (P : Fin F.card) {w : ℝ × ℝ}, w.1 ^ 2 + w.2 ^ 2 ≤ (d / 16) ^ 2 → w ∈ Ω P :=
  fun P {w} hw Q hQ => by
   set z := c2_lft (e₁ P) (e₂ P) (p₀ P) w
   have rp' : 0 < c2_rn w := Real.sqrt_pos.mpr (by positivity)
   have zp : inner ℝ z (p₀ P) = (c2_rn w)⁻¹ := by
    have l := (onb_lin (ho P) w.1 w.2 1).2.2.1; simp only [one_smul] at l
    rw [show z = c2_lft (e₁ P) (e₂ P) (p₀ P) w from rfl, c2_lft, inner_smul_left,
     RCLike.conj_to_real, l, mul_one]
   have dz : ‖z - p₀ P‖ ≤ d / 16 := Real.sqrt_sq (norm_nonneg (z - p₀ P)) ▸
    Real.sqrt_sq (by positivity : 0 ≤ d / 16) ▸ Real.sqrt_le_sqrt (by
     rw [norm_sub_sq_real, lu, pu, zp]
     have : 1 - (c2_rn w)⁻¹ ≤ (w.1 ^ 2 + w.2 ^ 2) / 2 := by
      set t := w.1 ^ 2 + w.2 ^ 2; have d2' := pow_le_pow_left₀ dp.le d40 2
      have t1 : 0 ≤ 1 - t / 2 := by norm_num1 at d2'; linarith
      suffices h : (1 - t / 2) * c2_rn w ≤ 1 by
       have hi := (le_div_iff₀ rp').mpr h; rw [one_div] at hi; linarith
      rw [← Real.sqrt_sq (mul_nonneg t1 rp'.le)]; nth_rw 2 [← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, c2_rn, Real.sq_sqrt (by positivity : 0 ≤ 1 + w.1 ^ 2 + w.2 ^ 2)]
      rw [show 1 + w.1 ^ 2 + w.2 ^ 2 = 1 + t from add_assoc 1 _ _]
      linarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 3 - t by norm_num1 at d2'; linarith)]
     linarith)
   have dq : d / 16 < ‖z - p₀ Q‖ := by
    linarith [psep P Q hQ.symm, norm_sub_rev (p₀ P) z,
     (by simpa using norm_add_le (p₀ P - z) (z - p₀ Q) : ‖p₀ P - p₀ Q‖ ≤ _)]
   have lt : inner ℝ z (p₀ Q - p₀ P) < 0 := by
    have := pow_lt_pow_left₀ dq (by positivity) (by omega : 2 ≠ 0)
    have := pow_le_pow_left₀ (norm_nonneg _) dz 2
    rw [norm_sub_sq_real, lu, pu] at *; rw [inner_sub_right]; linarith
   rw [show w.1 • e₁ P + w.2 • e₂ P + p₀ P = c2_rn w • z by
    rw [show z = c2_lft (e₁ P) (e₂ P) (p₀ P) w from rfl, c2_lft, smul_smul,
     mul_inv_cancel₀ rp'.ne', one_smul], inner_smul_left, RCLike.conj_to_real]
   exact mul_neg_of_pos_of_neg rp' lt
 have Ωu : ∀ (P : Fin F.card) {w}, w ∈ Ω P → w.1 ^ 2 + w.2 ^ 2 ≤ 36 * d ^ 2 := fun P {w} hw => by
  set z := c2_lft (e₁ P) (e₂ P) (p₀ P) w
  have rp' : 0 < c2_rn w := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨Q, hQ⟩ := pcov z (lu P w)
  have ge : inner ℝ z (p₀ Q) ≤ inner ℝ z (p₀ P) := by
   by_cases e : Q = P
   · rw [e]
   have hq' := hw Q e; rw [show w.1 • e₁ P + w.2 • e₂ P + p₀ P = c2_rn w • z by
    rw [show z = c2_lft (e₁ P) (e₂ P) (p₀ P) w from rfl, c2_lft, smul_smul,
     mul_inv_cancel₀ rp'.ne', one_smul], inner_smul_left, inner_sub_right,
    RCLike.conj_to_real] at hq'
   by_contra g; linarith [mul_nonneg rp'.le (show 0 ≤ inner ℝ z (p₀ Q) - inner ℝ z (p₀ P) by
    linarith)]
  have nq := pow_le_pow_left₀ (norm_nonneg _) hQ 2; rw [norm_sub_sq_real, lu, pu] at nq
  have zp : 1 - 9 / 2 * d ^ 2 ≤ (c2_rn w)⁻¹ := by
   have l := (onb_lin (ho P) w.1 w.2 1).2.2.1; simp only [one_smul] at l
   have : inner ℝ z (p₀ P) = (c2_rn w)⁻¹ := by
    rw [show z = c2_lft (e₁ P) (e₂ P) (p₀ P) w from rfl, c2_lft, inner_smul_left,
     RCLike.conj_to_real, l, mul_one]
   linarith
  have d2' := pow_le_pow_left₀ dp.le d40 2
  have cl : c2_rn w ^ 2 ≤ 4 := by
   have : (1 / 2 : ℝ) ≤ (c2_rn w)⁻¹ := by norm_num1 at d2'; linarith
   have := (le_inv_comm₀ (by norm_num1) rp').mp this
   linarith [pow_le_pow_left₀ rp'.le this 2]
  have rs : c2_rn w ^ 2 = 1 + w.1 ^ 2 + w.2 ^ 2 := Real.sq_sqrt (by positivity)
  have m1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num1 at d2'; linarith) zp 2)
   (sq_nonneg (c2_rn w))
  rw [← mul_pow (c2_rn w) (c2_rn w)⁻¹, mul_inv_cancel₀ rp'.ne', one_pow] at m1
  have m2 : c2_rn w ^ 2 * (1 - 9 * d ^ 2) ≤ 1 := (mul_le_mul_of_nonneg_left
   (by linarith [sq_nonneg (d ^ 2)] : 1 - 9 * d ^ 2 ≤ (1 - 9 / 2 * d ^ 2) ^ 2)
   (sq_nonneg _)).trans m1
  linarith [mul_le_mul_of_nonneg_right cl (by positivity : 0 ≤ 9 * d ^ 2)]
 let cP (P) := c2_cfn (e₁ P) (e₂ P) (p₀ P) '' {q | (q 0, q 1) ∈ Ω P ∧ 0 < q 2 ∧ q 2 < 1}
 have cm : ∀ (P : Fin F.card) {x}, x ∈ cP P → ∀ Q ≠ P, inner ℝ x (p₀ Q - p₀ P) < 0 := by
  rintro P _ ⟨q, ⟨qΩ, q0, _⟩, rfl⟩ Q hQ
  simp only [c2_cfn, inner_smul_left, RCLike.conj_to_real]
  exact mul_neg_of_pos_of_neg (mul_pos q0 (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))))
   (qΩ Q hQ)
 have dj : Pairwise (fun x y => Disjoint (cP x) (cP y)) := fun P Q h =>
  Set.disjoint_left.mpr fun x hP hQ => by
  have a := cm P hP Q h.symm; have b := cm Q hQ P h; rw [inner_sub_right] at a b; linarith
 have bn : volume (Metric.ball (0 : c2_E) 1 \ ⋃ P, cP P) = 0 :=
  measure_mono_null (t := {0} ∪ ⋃ (P : Fin F.card) (Q) (_ : P ≠ Q),
    (LinearMap.ker (innerSL ℝ (p₀ Q - p₀ P)).toLinearMap : Set c2_E))
   (fun x ⟨xb, nc⟩ => Classical.byContradiction fun nk => by
    have x0 : x ≠ 0 := fun h => nk (Or.inl h)
    have xp := norm_pos_iff.mpr x0; have xl : ‖x‖ < 1 := by simpa [dist_zero_right] using xb
    obtain ⟨P, -, hP⟩ := Finset.exists_max_image Finset.univ (fun P => inner ℝ x (p₀ P))
     Finset.univ_nonempty
    have gt : ∀ Q ≠ P, inner ℝ x (p₀ Q - p₀ P) < 0 := fun Q hQ => by
     rw [inner_sub_right]; refine sub_neg.mpr (lt_of_le_of_ne (hP Q (Finset.mem_univ Q)) fun e =>
      nk (Or.inr <| Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨Q, Set.mem_iUnion.mpr
       ⟨hQ.symm, ?_⟩⟩⟩))
     exact show inner ℝ (p₀ Q - p₀ P) x = 0 by rw [real_inner_comm, inner_sub_right, e, sub_self]
    have pp : 0 < inner ℝ x (p₀ P) := by
     obtain ⟨Q, hQ⟩ := pcov (‖x‖⁻¹ • x) (by simp [norm_smul, inv_mul_cancel₀ xp.ne'])
     have := pow_le_pow_left₀ (norm_nonneg _) hQ 2
     rw [norm_sub_sq_real, show ‖‖x‖⁻¹ • x‖ = 1 by simp [norm_smul, inv_mul_cancel₀ xp.ne'], pu,
      inner_smul_left, RCLike.conj_to_real] at this
     have d2' := pow_le_pow_left₀ dp.le d40 2
     have q0 : 0 < inner ℝ x (p₀ Q) := (mul_pos_iff_of_pos_left (inv_pos.mpr xp)).mp
      (by norm_num1 at d2'; linarith)
     exact q0.trans_le (hP Q (Finset.mem_univ Q))
    set w : ℝ × ℝ := (inner ℝ x (e₁ P) / inner ℝ x (p₀ P), inner ℝ x (e₂ P) / inner ℝ x (p₀ P))
    have ry : w.1 • e₁ P + w.2 • e₂ P + p₀ P = (inner ℝ x (p₀ P))⁻¹ • x := by
     have ex := congrArg ((inner ℝ x (p₀ P))⁻¹ • ·) (onb_expand (ho P) x)
     rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ pp.ne',
      one_smul] at ex
     rw [ex]; simp only [w, div_eq_mul_inv, mul_comm]
    have nr : c2_rn w = ‖x‖ * (inner ℝ x (p₀ P))⁻¹ := by
     have l := (onb_lin (ho P) w.1 w.2 1).2.2.2; simp only [one_smul, ry, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr pp.le)] at l
     rw [c2_rn, show 1 + w.1 ^ 2 + w.2 ^ 2 = w.1 ^ 2 + w.2 ^ 2 + 1 ^ 2 by ring1, ← l,
      Real.sqrt_sq (by positivity), mul_comm]
    refine nc (Set.mem_iUnion.mpr ⟨P, ![w.1, w.2, ‖x‖], ⟨fun Q hQ => by
     dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
     rw [ry, inner_smul_left, RCLike.conj_to_real]
     exact mul_neg_of_pos_of_neg (inv_pos.mpr pp) (gt Q hQ), xp, xl⟩, ?_⟩)
    simp only [c2_cfn, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, ry, nr, smul_smul]
    rw [show ‖x‖ * (‖x‖ * (inner ℝ x (p₀ P))⁻¹)⁻¹ * (inner ℝ x (p₀ P))⁻¹ = 1 by
     field_simp [xp.ne', pp.ne'], one_smul])
   (measure_union_null (measure_singleton 0) (measure_iUnion_null fun P => measure_iUnion_null
    fun Q => measure_iUnion_null fun h => Measure.addHaar_submodule _ _ fun ht =>
     sub_ne_zero.mpr (fun e => by linarith [psep Q P h.symm, show ‖p₀ Q - p₀ P‖ = 0 by simp [e]])
      (inner_self_eq_zero.mp (show inner ℝ (p₀ Q - p₀ P) (p₀ Q - p₀ P) = 0 from
       LinearMap.mem_ker.mp (ht ▸ Submodule.mem_top)))))
 exact ⟨F.card, e₁, e₂, p₀, Ω, fun P => ⟨ho P, Ωo P, Ωc P, Ωi P, Ωu P⟩, dj, bn⟩

/-- Seam-free two-scale Voronoi-Delone `A_2` radial-projection upper bound: for every `n >= 4`,
there exists an `n`-point subset `T` of the unit sphere whose convex hull satisfies
`volumeDeficit T <= fejesTothConstant / n + C_up / n ^ (4 / 3)` with a universal constant
`C_up > 0`. -/
theorem exists_inscribed_volumeDeficit_upper_bound :
    ∃ C_up : ℝ, 0 < C_up ∧
      ∀ n : ℕ, 4 ≤ n →
        ∃ T : Finset (EuclideanSpace ℝ (Fin 3)),
          IsInscribedPointSet n T ∧
            volumeDeficit T ≤ fejesTothConstant / (n : ℝ) + C_up / (n : ℝ) ^ ((4 : ℝ) / 3) := by
 classical
 set K₀ : ℝ := 10 ^ 5; set N₀ : ℕ := 10 ^ 24
 set C_up : ℝ := max (100 * K₀) (6 * (N₀ : ℝ) ^ ((4 : ℝ) / 3))
 refine ⟨C_up, by positivity, fun n _ => ?_⟩
 by_cases sm : n < N₀
 · obtain ⟨T, hT⟩ := c2_icard n; refine ⟨T, hT, ?_⟩
   have h6' : (6 : ℝ) ≤ C_up / (n : ℝ) ^ ((4 : ℝ) / 3) :=
    (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < n) _)).mpr
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.mpr sm.le)
     (by norm_num1)) (by norm_num1)).trans (le_max_right _ _ : _ ≤ C_up))
   have fn : 0 ≤ fejesTothConstant / n := by unfold fejesTothConstant; positivity
   have pn : 0 ≤ polyVolume T := ENNReal.toReal_nonneg
   unfold volumeDeficit unitBallVolume; linarith [Real.pi_le_four, h6']
 have np : (0 : ℝ) < n := by positivity
 have rp : ∀ a b : ℝ, (n : ℝ) ^ a * (n : ℝ) ^ b = (n : ℝ) ^ (a + b) :=
  fun a b => (Real.rpow_add np a b).symm
 set n6 := (n : ℝ) ^ ((1 : ℝ) / 6); set n3 := (n : ℝ) ^ ((1 : ℝ) / 3)
 have h6 : (10 : ℝ) ^ 4 ≤ n6 := (show (10 : ℝ) ^ 4 = ((10 : ℝ) ^ 24) ^ ((1 : ℝ) / 6) by
  rw [← Real.rpow_natCast 10 24, ← Real.rpow_mul (by norm_num1)]; norm_num1) ▸
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast le_of_not_gt sm) (by norm_num1)
 have e3 : n3 = n6 ^ 2 := by dsimp only [n3, n6]; rw [sq, rp]; congr 1; norm_num1
 have h3 : (10 : ℝ) ^ 8 ≤ n3 := e3 ▸ (by norm_num1 : (10 : ℝ) ^ 8 = ((10 : ℝ) ^ 4) ^ 2) ▸
  pow_le_pow_left₀ (by positivity) h6 2
 set d : ℝ := n6⁻¹; have dp : 0 < d := inv_pos.mpr (by positivity)
 have d2 : d ^ 2 = 1 / n3 := by rw [e3, one_div, inv_pow]
 have d40 : d ≤ 1 / 40 := by
  rw [show d = 1 / n6 from inv_eq_one_div n6]
  exact one_div_le_one_div_of_le (by norm_num1) (by linarith)
 set s := hexEdgeScale n * Real.sqrt (1 + K₀ / n3)
 have sp : 0 < s := by unfold s hexEdgeScale; positivity
 have ss : s ^ 2 = 8 * Real.pi / (Real.sqrt 3 * n) * (1 + K₀ / n3) := by
  simp only [s, hexEdgeScale, mul_pow]; rw [Real.sq_sqrt (by positivity),
   Real.sq_sqrt (by positivity)]
 have r3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
  rw [← Real.sqrt_sq (by norm_num1 : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num1)
 have k1 : K₀ / n3 ≤ 1 := (div_le_one (by positivity)).mpr (by simp only [K₀]; linarith)
 have pi13 : 4 * Real.pi ≤ 13 := by linarith [pi_bounds_d4.2]
 have pi1 : (1 : ℝ) ≤ 4 * Real.pi := by linarith [pi_bounds_d4.1]
 have sn : s ≤ 6 / Real.sqrt n := Real.sqrt_sq sp.le ▸
  Real.sqrt_sq (by positivity : 0 ≤ 6 / Real.sqrt n) ▸ Real.sqrt_le_sqrt (by
   rw [ss, div_pow, Real.sq_sqrt np.le, show 8 * Real.pi / (Real.sqrt 3 * n) * (1 + K₀ / n3) =
    8 * Real.pi * (1 + K₀ / n3) / Real.sqrt 3 / n by ring1]
   refine div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) np.le
   linarith [mul_le_mul (show 8 * Real.pi ≤ 26 by linarith) (show 1 + K₀ / n3 ≤ 2 by linarith)
    (by positivity) (by norm_num1)])
 have sd : s / d ≤ 6 / n3 := by
  have qn : Real.sqrt n = n6 * n3 := by
   dsimp [n6, n3]; rw [Real.sqrt_eq_rpow, rp]; congr 1; norm_num1
  rw [div_eq_mul_inv, inv_inv]
  exact (mul_le_mul_of_nonneg_right (qn ▸ sn) (by positivity)).trans_eq
   (by field_simp [(by positivity : 0 < n6).ne'])
 obtain ⟨m, e₁, e₂, p₀, Ω, hP, dj, bn⟩ := c2_vor dp d40
 have ho : ∀ P, Orthonormal ℝ ![e₁ P, e₂ P, p₀ P] := fun P => (hP P).1
 have Ωo : ∀ P, IsOpen (Ω P) := fun P => (hP P).2.1
 have Ωc : ∀ P, Convex ℝ (Ω P) := fun P => (hP P).2.2.1
 have Ωi : ∀ P {w : ℝ × ℝ}, w.1 ^ 2 + w.2 ^ 2 ≤ (d / 16) ^ 2 → w ∈ Ω P :=
  fun P => (hP P).2.2.2.1
 have Ωu : ∀ P {w : ℝ × ℝ}, w ∈ Ω P → w.1 ^ 2 + w.2 ^ 2 ≤ 36 * d ^ 2 :=
  fun P => (hP P).2.2.2.2
 let cP (P) := c2_cfn (e₁ P) (e₂ P) (p₀ P) '' {q | (q 0, q 1) ∈ Ω P ∧ 0 < q 2 ∧ q 2 < 1}
 have lu : ∀ P w, ‖c2_lft (e₁ P) (e₂ P) (p₀ P) w‖ = 1 := fun P => c2_lu (ho P)
 let Ω4 (P : Fin m) := {w : ℝ × ℝ | ∃ w₀ ∈ Ω P, (w.1 - w₀.1) ^ 2 + (w.2 - w₀.2) ^ 2 ≤ (4 * s) ^ 2}
 set η := 64 * (s / d); have ηp : 0 < η := by positivity
 have Ωb : ∀ P, volume (Ω4 P) ≠ ⊤ ∧
     volume (Ω4 P) ≤ ENNReal.ofReal ((1 + η) ^ 2 * (1 + 72 * d ^ 2) * 3) * volume (cP P) :=
  fun P => by
   let dL : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ := (1 + η) • LinearMap.id
   have dil : Ω4 P ⊆ dL '' Ω P := fun w ⟨w₀, hw₀, hds⟩ => by
    let u : ℝ × ℝ := (η⁻¹ * (w.1 - w₀.1), η⁻¹ * (w.2 - w₀.2))
    have hu : u ∈ Ω P := Ωi P (by
     simp only [u, mul_pow, ← mul_add]
     exact (mul_le_mul_of_nonneg_left hds (by positivity)).trans_eq
      (by simp only [η]; field_simp [sp.ne', dp.ne']; ring1))
    refine ⟨(1 + η)⁻¹ • w₀ + (η * (1 + η)⁻¹) • u, Ωc P hw₀ hu (by positivity) (by positivity)
     (by field_simp [(by positivity : 0 < 1 + η).ne']), ?_⟩
    have hη1 : 1 + η ≠ 0 := (by positivity : 0 < 1 + η).ne'
    ext <;> (simp only [dL, u, LinearMap.smul_apply, LinearMap.id_apply, Prod.fst_add,
     Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp [ηp.ne', hη1]; ring1)
   have dn : volume (Ω P) ≤ ENNReal.ofReal ((1 + 72 * d ^ 2) * 3) * volume (cP P) := by
    change _ ≤ _ * volume ((fun q : Fin 3 → ℝ =>
     (q 2 * (Real.sqrt (1 + q 0 ^ 2 + q 1 ^ 2))⁻¹) • _) '' _)
    rw [volume_frameGnomCone_region (e₁ P) (e₂ P) (p₀ P) (ho P) _ (Ωo P).measurableSet (fun _ => 0)
     (fun _ => 1) measurable_const measurable_const (fun _ _ => le_rfl) (fun _ _ => zero_le_one),
     ← setLIntegral_one, ← lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop))]
    refine setLIntegral_mono (Measurable.const_mul (Measurable.ennreal_ofReal (by fun_prop)) _)
     fun w hw => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_; set D := 1 + w.1 ^ 2 + w.2 ^ 2
    rw [show (1 + 72 * d ^ 2) * 3 * ((1 ^ 3 - 0 ^ 3) / 3 * (Real.sqrt D)⁻¹ ^ 3) =
     (1 + 72 * d ^ 2) / Real.sqrt D ^ 3 by rw [inv_pow]; ring1, one_le_div (by positivity)]
    exact Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt D ^ 3) ▸
     Real.sqrt_sq (by positivity : 0 ≤ 1 + 72 * d ^ 2) ▸ Real.sqrt_le_sqrt (by
      rw [← pow_mul, show 3 * 2 = 2 * 3 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
      have d2' := pow_le_pow_left₀ dp.le d40 2
      have d4' : d ^ 4 ≤ 1 / 1600 ^ 2 := by
       rw [show d ^ 4 = (d ^ 2) ^ 2 by ring1]; exact (pow_le_pow_left₀ (sq_nonneg d) d2' 2).trans
        (by norm_num1)
      refine (pow_le_pow_left₀ (by positivity) (show D ≤ 1 + 36 * d ^ 2 by linarith [Ωu P hw])
       3).trans ?_
      linarith [mul_nonneg (by positivity : 0 ≤ 36 * d ^ 2)
       (show 0 ≤ 1 + 36 * d ^ 2 - 1296 * d ^ 4 by norm_num1 at d4'; linarith [sq_nonneg d])])
   have hsm : volume (dL '' Ω P) = ENNReal.ofReal ((1 + η) ^ 2) * volume (Ω P) := by
    rw [Measure.addHaar_image_linearMap, LinearMap.det_smul, Module.finrank_prod,
     Module.finrank_self, LinearMap.det_id, mul_one, abs_of_nonneg (by positivity)]
   have vl : volume (Ω4 P) ≤ ENNReal.ofReal ((1 + η) ^ 2 * (1 + 72 * d ^ 2) * 3) * volume (cP P) :=
    ((measure_mono dil).trans_eq hsm).trans
     ((show _ * volume (Ω P) ≤ _ * (ENNReal.ofReal ((1 + 72 * d ^ 2) * 3) * volume (cP P)) by
       gcongr).trans_eq (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]))
   have cb : cP P ⊆ Metric.ball 0 1 := by
    rintro _ ⟨q, ⟨_, q0, q1⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, show c2_cfn (e₁ P) (e₂ P) (p₀ P) q =
     q 2 • c2_lft (e₁ P) (e₂ P) (p₀ P) (q 0, q 1) by rw [c2_cfn, c2_lft, mul_smul],
     norm_smul, Real.norm_of_nonneg q0.le, lu, mul_one]; exact q1
   have cf : volume (cP P) ≠ ⊤ := ne_top_of_le_ne_top (unitBallVolume_eq ▸ ENNReal.ofReal_ne_top)
    (measure_mono cb)
   exact ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top cf) vl, vl⟩
 have sΩ : (∑ P, (volume (Ω4 P)).toReal) ≤ 4 * Real.pi + (K₀ - 200) / n3 := by
  have sc : (∑ P, volume (cP P)) ≤ ENNReal.ofReal unitBallVolume := by
   rw [← measure_biUnion_finset (fun _ _ _ _ h => dj h) fun P _ =>
    measurableSet_frameGnomCone (ho P) (Ωo P).measurableSet, ← unitBallVolume_eq]
   refine measure_mono fun _ hx => ?_
   obtain ⟨P, -, q, ⟨_, q0, q1⟩, rfl⟩ := Set.mem_iUnion₂.mp hx
   rw [Metric.mem_ball, dist_zero_right, show c2_cfn (e₁ P) (e₂ P) (p₀ P) q =
    q 2 • c2_lft (e₁ P) (e₂ P) (p₀ P) (q 0, q 1) by rw [c2_cfn, c2_lft, mul_smul],
    norm_smul, Real.norm_of_nonneg q0.le, lu, mul_one]; exact q1
  have sl := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
   ((Finset.sum_le_sum fun P _ => (Ωb P).2).trans (by rw [← Finset.mul_sum]; gcongr))
  rw [ENNReal.toReal_sum fun P _ => (Ωb P).1, ENNReal.toReal_mul,
   ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal
    (by unfold unitBallVolume; positivity)] at sl
  refine sl.trans ?_; rw [show (1 + η) ^ 2 * (1 + 72 * d ^ 2) * 3 * unitBallVolume =
   (1 + η) ^ 2 * (1 + 72 * d ^ 2) * (4 * Real.pi) by unfold unitBallVolume; ring1]
  have ηl : η ≤ 800 / n3 := (mul_le_mul_of_nonneg_left sd (by norm_num1)).trans
   (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num1) (by positivity))
  have η1 : η ≤ 1 := ηl.trans ((div_le_one (by positivity)).mpr (by linarith))
  have d1 : 72 * d ^ 2 ≤ 72 / n3 := by rw [d2, mul_one_div]
  have f1 : (1 + η) ^ 2 ≤ 1 + 3 * η := by linarith [mul_le_of_le_one_right ηp.le η1]
  have f2 : (1 + 3 * η) * (1 + 72 * d ^ 2) ≤ 1 + 5000 / n3 := by
   have : 72 * d ^ 2 ≤ 1 := d1.trans ((div_le_one (by positivity)).mpr (by linarith))
   have : (1 + 3 * η) * (1 + 72 * d ^ 2) ≤ 1 + 6 * η + 72 * d ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 3 * η)]
   have : 6 * (800 / n3) + 72 / n3 ≤ 5000 / n3 := by
    rw [← mul_div_assoc, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num1) (by positivity)
   linarith
  linarith [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right f1 (by positivity)).trans f2)
   (by positivity : 0 ≤ 4 * Real.pi),
   show 5000 / n3 * (4 * Real.pi) ≤ (K₀ - 200) / n3 by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right
     (by simp only [K₀]; linarith) (by positivity)]
 obtain ⟨cs0, ts0, pk⟩ := c2_pack sp
 have tF : ∀ P, {z | (closure (c2_tS s z) ∩ Ω P).Nonempty}.Finite := fun P => by
  by_contra h; set c := Real.sqrt 3 / 4 * s ^ 2; have cp : 0 < c := by positivity
  obtain ⟨S, hS, sc⟩ := Set.Infinite.exists_subset_card_eq h
   (Nat.floor ((volume (Ω4 P)).toReal / c) + 1)
  have := (pk (Ωb P).1).2 S fun z hz _ hw => let ⟨w₀, a, b⟩ := hS hz; ⟨w₀, b, ts0 z a hw⟩
  rw [sc, ← le_div_iff₀ cp] at this; push_cast at this
  linarith [Nat.lt_floor_add_one ((volume (Ω4 P)).toReal / c)]
 let tP (P : Fin m) := (tF P).toFinset
 let vP (P : Fin m) := (tP P).biUnion fun z => Finset.univ.image (c2_tV z)
 let oct : Finset c2_E := {WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![-1, 0, 0]}
 let T₀ : Finset c2_E := oct ∪ Finset.univ.biUnion fun P : Fin m =>
  (vP P).image fun g => c2_lft (e₁ P) (e₂ P) (p₀ P) (a2Lin s (g.1, g.2))
 have cT : T₀.card ≤ n := by
  have vp : ∀ P, ((vP P).card : ℝ) * (Real.sqrt 3 / 2 * s ^ 2) ≤ (volume (Ω4 P)).toReal := fun P =>
   (pk (Ωb P).1).1 _ fun g hg _ hw => by
    obtain ⟨z, hz, hi⟩ := Finset.mem_biUnion.mp hg; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨w₀, cl, mΩ⟩ := (Set.Finite.mem_toFinset _).mp hz; exact ⟨w₀, mΩ, cs0 z k cl hw⟩
  have ct' : (T₀.card : ℝ) ≤ 2 + ∑ P, ((vP P).card : ℝ) := by
   exact_mod_cast (Finset.card_union_le _ _).trans (add_le_add Finset.card_le_two
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)))
  set cA := Real.sqrt 3 / 2 * s ^ 2; have ap : 0 < cA := by positivity
  have ae : cA = 4 * Real.pi / n * (1 + K₀ / n3) := by
   simp only [cA, ss]; field_simp [(by positivity : Real.sqrt 3 ≠ 0), np.ne']; ring1
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have nl : n3 ≤ n := (Real.rpow_le_rpow_of_exponent_le n1
   (by norm_num1 : (1 : ℝ) / 3 ≤ 1)).trans_eq (Real.rpow_one _)
  have c2 : 2 * cA ≤ 200 / n3 := by
   rw [ae, show 2 * (4 * Real.pi / n * (1 + K₀ / n3)) = 2 * (4 * Real.pi) * (1 + K₀ / n3) / n by
    ring1]
   refine (div_le_div_of_nonneg_left (by positivity) (by positivity) nl).trans
    (div_le_div_of_nonneg_right ?_ (by positivity))
   linarith [mul_le_mul pi13 (show 1 + K₀ / n3 ≤ 2 by linarith) (by positivity) (by norm_num1)]
  have hle : (T₀.card : ℝ) ≤ n := le_of_mul_le_mul_right (a := cA) (by
   have h1 : (∑ P, ((vP P).card : ℝ)) * cA ≤ 4 * Real.pi + (K₀ - 200) / n3 := by
    rw [Finset.sum_mul]; exact (Finset.sum_le_sum fun P _ => vp P).trans sΩ
   have h2 : (n : ℝ) * cA = 4 * Real.pi + 4 * Real.pi * (K₀ / n3) := by
    rw [ae]; field_simp [np.ne']
   have h3 : (T₀.card : ℝ) * cA ≤ 2 * cA + (∑ P, ((vP P).card : ℝ)) * cA := by
    linarith [mul_le_mul_of_nonneg_right ct' ap.le]
   have h4 : K₀ / n3 ≤ 4 * Real.pi * (K₀ / n3) :=
    le_mul_of_one_le_left (by positivity : 0 ≤ K₀ / n3) pi1
   have h5 : (K₀ - 200) / n3 + 200 / n3 = K₀ / n3 := by rw [← add_div]; ring1
   linarith) ap
  exact_mod_cast hle
 obtain ⟨T, hTs, hT⟩ := pad_inscribed_to_card cT fun x hx => (Finset.mem_union.mp hx).elim
  (fun h => by rcases Finset.mem_insert.mp h with rfl | h
               · simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
               · rw [Finset.mem_singleton.mp h]; simp [EuclideanSpace.norm_eq, Fin.sum_univ_three])
  fun h => by obtain ⟨P, -, h⟩ := Finset.mem_biUnion.mp h
              obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h; exact lu P _
 have h0 : (0 : c2_E) ∈ convexHull ℝ (T : Set c2_E) := by
  convert convex_convexHull ℝ (T : Set c2_E) (subset_convexHull ℝ _ (hTs (Finset.mem_union_left _
    (Finset.mem_insert_self _ _)))) (subset_convexHull ℝ _ (hTs (Finset.mem_union_left _
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
   (by norm_num1 : (0 : ℝ) ≤ 1 / 2) (by norm_num1 : (0 : ℝ) ≤ 1 / 2) (by norm_num1) using 1
  ext i; fin_cases i <;> (change (0 : ℝ) = (1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * _; simp)
 refine ⟨T, hT, ?_⟩
 have cd : ∀ P, volume (cP P \ convexHull ℝ (T : Set c2_E)) ≤
     ENNReal.ofReal (s ^ 2 / 8 * (volume (Ω4 P)).toReal) := fun P => by
  obtain ⟨gN, gm, g0, gt⟩ := c2_gnull sp
  have cv : ∀ w ∈ Ω P, w ∉ gN → ∃ z ∈ tP P, w ∈ c2_tS s z := fun w wΩ ng =>
   let ⟨k, hm⟩ := gt w ng; ⟨_, (tF P).mem_toFinset.mpr ⟨w, subset_closure hm, wΩ⟩, hm⟩
  have gc : volume (c2_cfn (e₁ P) (e₂ P) (p₀ P) ''
      {q | (q 0, q 1) ∈ Ω P ∩ gN ∧ 0 < q 2 ∧ q 2 < 1}) = 0 := by
   change volume ((fun q : Fin 3 → ℝ => (q 2 * (Real.sqrt (1 + q 0 ^ 2 + q 1 ^ 2))⁻¹) • _) '' _) = 0
   rw [volume_frameGnomCone_region (e₁ P) (e₂ P) (p₀ P) (ho P) _ ((Ωo P).measurableSet.inter gm)
    (fun _ => 0) (fun _ => 1) measurable_const measurable_const (fun _ _ => le_rfl)
    (fun _ _ => zero_le_one),
    Measure.restrict_eq_zero.mpr (measure_mono_null Set.inter_subset_right g0),
    lintegral_zero_measure]
  have ta : ((tP P).card : ℝ) * (Real.sqrt 3 / 4 * s ^ 2) ≤ (volume (Ω4 P)).toReal :=
   (pk (Ωb P).1).2 _ fun z hz _ hw =>
    let ⟨w₀, cl, mΩ⟩ := (Set.Finite.mem_toFinset _).mp hz; ⟨w₀, mΩ, ts0 z cl hw⟩
  let sZ (z : (ℤ × ℤ) × Bool) := (c2_cfn (e₁ P) (e₂ P) (p₀ P) ''
   {q | (q 0, q 1) ∈ Ω P ∩ c2_tS s z ∧ 0 < q 2 ∧ q 2 < 1}) \ convexHull ℝ (T : Set c2_E)
  have hsb : cP P \ convexHull ℝ (T : Set c2_E) ⊆
      (c2_cfn (e₁ P) (e₂ P) (p₀ P) '' {q | (q 0, q 1) ∈ Ω P ∩ gN ∧ 0 < q 2 ∧ q 2 < 1}) ∪
      ⋃ z ∈ tP P, sZ z := by
   rintro _ ⟨⟨q, ⟨qΩ, q0, q1⟩, rfl⟩, nt⟩
   by_cases g : (q 0, q 1) ∈ gN
   · exact Or.inl ⟨q, ⟨⟨qΩ, g⟩, q0, q1⟩, rfl⟩
   · obtain ⟨z, hz, qz⟩ := cv _ qΩ g
     exact Or.inr (Set.mem_iUnion₂.mpr ⟨z, hz, ⟨q, ⟨⟨qΩ, qz⟩, q0, q1⟩, rfl⟩, nt⟩)
  refine ((measure_mono hsb).trans ((measure_union_le _ _).trans
   (by rw [gc, zero_add]; exact measure_biUnion_finset_le (tP P) sZ))).trans
   ((Finset.sum_le_sum fun z hz =>
   by have eq : convexHull ℝ (convexHull ℝ (T : Set c2_E)) = convexHull ℝ (T : Set c2_E) :=
       (convexHull_min Set.Subset.rfl (convex_convexHull ℝ _)).antisymm (subset_convexHull ℝ _)
      simpa only [eq] using c2_tdef sp z (ho P) (fun k => subset_convexHull ℝ _
    (hTs (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P, Finset.mem_univ _,
     Finset.mem_image.mpr ⟨c2_tV z k, Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image_of_mem _
      (Finset.mem_univ k)⟩, rfl⟩⟩)))) h0 (Ω P)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
   ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_left_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ta (by positivity))
 have dsb : Metric.ball (0 : c2_E) 1 \ convexHull ℝ (T : Set c2_E) ⊆
     (Metric.ball (0 : c2_E) 1 \ ⋃ P, cP P) ∪ ⋃ P, (cP P \ convexHull ℝ (T : Set c2_E)) :=
  fun x ⟨b, nt⟩ => by
   by_cases c : x ∈ ⋃ P, cP P
   · obtain ⟨P, hP⟩ := Set.mem_iUnion.mp c; exact Or.inr (Set.mem_iUnion.mpr ⟨P, hP, nt⟩)
   · exact Or.inl ⟨b, c⟩
 have dv : volume (Metric.ball (0 : c2_E) 1 \ convexHull ℝ (T : Set c2_E)) ≤
     ENNReal.ofReal (s ^ 2 / 8 * (4 * Real.pi + (K₀ - 200) / n3)) :=
  ((measure_mono dsb).trans ((measure_union_le _ _).trans
   (by rw [bn, zero_add]; exact measure_iUnion_fintype_le volume _))).trans
   ((Finset.sum_le_sum fun P _ => cd P).trans (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left sΩ (by positivity))))
 set KT := convexHull ℝ (T : Set c2_E)
 have cf : volume KT ≠ ⊤ := ne_top_of_le_ne_top
  (by rw [Measure.addHaar_closedBall_eq_addHaar_ball, unitBallVolume_eq]
      exact ENNReal.ofReal_ne_top)
  (measure_mono (convexHull_min (fun x hx => by
   simp [dist_eq_norm, hT.2 x (Finset.mem_coe.mp hx)]) (convex_closedBall (0 : c2_E) 1)))
 have usb : Metric.ball (0 : c2_E) 1 ⊆ Metric.ball (0 : c2_E) 1 \ KT ∪ KT := fun x hx => by
  by_cases m : x ∈ KT; exacts [Or.inr m, Or.inl ⟨hx, m⟩]
 have hl := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, cf⟩)
  ((unitBallVolume_eq.symm.trans_le ((measure_mono usb).trans (measure_union_le _ _))).trans
   (add_le_add_left dv _))
 rw [ENNReal.toReal_ofReal (by unfold unitBallVolume; positivity),
  ENNReal.toReal_add ENNReal.ofReal_ne_top cf, ENNReal.toReal_ofReal (by positivity)] at hl
 refine (show volumeDeficit T ≤ s ^ 2 / 8 * (4 * Real.pi + (K₀ - 200) / n3) by
  unfold volumeDeficit polyVolume; linarith).trans ?_
 have qk : (1 + K₀ / n3) ^ 2 ≤ 1 + 3 * K₀ / n3 := by
  have hq : (K₀ / n3) ^ 2 ≤ K₀ / n3 := by
   rw [sq]; exact mul_le_of_le_one_right (by positivity) k1
  rw [show 1 + 3 * K₀ / n3 = 1 + 2 * (K₀ / n3) + K₀ / n3 by ring1]; linarith
 have ft : fejesTothConstant ≤ 28 := by
  unfold fejesTothConstant; rw [div_le_iff₀ (by positivity)]
  have := (pow_le_pow_left₀ Real.pi_pos.le pi_bounds_d4.2.le 2).trans (by norm_num1 : _ ≤ (10 : ℝ))
  linarith
 have n43 : (n : ℝ) * n3 = (n : ℝ) ^ ((4 : ℝ) / 3) := by
  dsimp only [n3]; rw [← Real.rpow_one_add' np.le (by norm_num1)]; congr 1; norm_num1
 rw [ss]
 refine (mul_le_mul_of_nonneg_left (show 4 * Real.pi + (K₀ - 200) / n3 ≤
   4 * Real.pi * (1 + K₀ / n3) by
    linarith [le_mul_of_one_le_left (by positivity : 0 ≤ K₀ / n3) pi1,
     div_le_div_of_nonneg_right (show K₀ - 200 ≤ K₀ by norm_num1) (by positivity : 0 ≤ n3)])
  (by positivity)).trans ((show _ = fejesTothConstant / n * (1 + K₀ / n3) ^ 2 by
   unfold fejesTothConstant; ring1).trans_le ((mul_le_mul_of_nonneg_left qk
    (by unfold fejesTothConstant; positivity)).trans ?_))
 rw [mul_add, mul_one, div_mul_div_comm, n43]
 have hcm : 100 * K₀ ≤ C_up := le_max_left _ _
 exact add_le_add_right (div_le_div_of_nonneg_right (by
  linarith [mul_le_mul_of_nonneg_right ft (by positivity : 0 ≤ 3 * K₀)]) (by positivity)) _

private lemma inner3_eq (a b : EuclideanSpace ℝ (Fin 3)) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2
  * b 2 := by
 rw [PiLp.inner_apply, Fin.sum_univ_three]
 exact congrArg₂ _ (congrArg₂ _ (mul_comm ..) (mul_comm ..)) (mul_comm ..)
private lemma norm3_sq_eq (a : EuclideanSpace ℝ (Fin 3)) : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 :=
 by rw [← real_inner_self_eq_norm_sq, inner3_eq, sq, sq, sq]
section w3a_s
open Finset Metric RealInnerProductSpace
private lemma w3a_F {a b : ℝ} : 0 ≤ a → b ≤ 0 → a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
private lemma w3a_x {a b c : ℝ} : a ≤ b → 0 ≤ c → c * a ≤ c * b := mul_le_mul_of_nonneg_left
private lemma w3a_u {u : EuclideanSpace ℝ (Fin 3)} : u ≠ 0 → ‖‖u‖⁻¹ • u‖ = 1 := norm_smul_inv_norm
private lemma w3a_p (x : EuclideanSpace ℝ (Fin 3)) : ⟪x, 0⟫ = 0 := inner_zero_right _
private lemma w3a_n (a : EuclideanSpace ℝ (Fin 3)) b : ⟪a, -b⟫ = -⟪a, b⟫ := inner_neg_right ..
private lemma w3a_l a b (c : EuclideanSpace ℝ (Fin 3)) : ⟪a + b, c⟫ = ⟪a, c⟫ + ⟪b, c⟫ :=
 inner_add_left ..
private lemma w3a_j (a : EuclideanSpace ℝ (Fin 3)) b c : ⟪a, b + c⟫ = ⟪a, b⟫ + ⟪a, c⟫ :=
 inner_add_right ..
private lemma w3a_c {α p} [DecidablePred p] {s : Finset α} {a} : a ∈ s.filter p → a ∈ s ∧ p a :=
 mem_filter.1
private lemma w3a_h {α p s x} : x ∈ @filter α p (Classical.decPred p) s ↔ x ∈ s ∧ p x := @mem_filter
 ..
private lemma w3a_e {α p} [DecidablePred p] {s : Finset α} {a} (h : a ∈ s) (g : p a) : a ∈ s.filter
 p := mem_filter.2 ⟨h, g⟩
private lemma w3a_K {a b s t c : ℝ} (p : 0 ≤ s) (q : 0 ≤ t) (e : s + t = 1) (x : a ≤ c) (y : b ≤ c)
 : s * a + t * b ≤ c := (add_le_add (w3a_x x p) (w3a_x y q)).trans_eq ((add_mul ..).symm.trans
  (e.symm ▸ one_mul c))
private lemma w3a_y {a b c : EuclideanSpace ℝ (Fin 3)} (h : Orthonormal ℝ ![a, b, c]) : ‖a‖ = 1 ∧
 ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ ⟪a, b⟫ = 0 ∧ ⟪b, c⟫ = 0 ∧ ⟪c, a⟫ = 0 :=
 let f i j := @h.2 i j; ⟨h.1 0, h.1 1, h.1 2, f 0 1 (by cases ·), f 1 2 (by cases ·), f 2 0 (by
  cases ·)⟩
private lemma w3a_g {u : EuclideanSpace ℝ (Fin 3)} (h : ‖u‖ = 1) : ⟪u, u⟫ = 1 :=
 (real_inner_self_eq_norm_sq u).trans (h.symm ▸ one_pow 2)
private lemma w3a_r {u : EuclideanSpace ℝ (Fin 3)} (h : ‖u‖ = 1) : u ≠ 0 := norm_ne_zero_iff.1 (h ▸
 one_ne_zero)
private lemma w3a_f (r : ℝ) a (b : EuclideanSpace ℝ (Fin 3)) : ⟪r • a, b⟫ = r * ⟪a, b⟫ :=
 real_inner_smul_left ..
private lemma w3a_a (r : ℝ) (a : EuclideanSpace ℝ (Fin 3)) b : ⟪a, r • b⟫ = r * ⟪a, b⟫ :=
 real_inner_smul_right ..
private lemma w3a_L {a b v : EuclideanSpace ℝ (Fin 3)} (h : ⟪a, v⟫ ≤ ⟪b, v⟫) : ⟪a, ‖v‖⁻¹ • v⟫ ≤ ⟪b,
 ‖v‖⁻¹ • v⟫ := (w3a_a ..).trans_le ((w3a_x h (inv_nonneg.2 (norm_nonneg v))).trans_eq (w3a_a
  ..).symm)
private lemma w3a_d a (b : EuclideanSpace ℝ (Fin 3)) : ⟪b, a⟫ = ⟪a, b⟫ := real_inner_comm ..
private lemma w3a_b a b (c : EuclideanSpace ℝ (Fin 3)) : ⟪a - b, c⟫ = ⟪a, c⟫ - ⟪b, c⟫ :=
 inner_sub_left ..
private lemma w3a_m (s t : ℝ) a b (c : EuclideanSpace ℝ (Fin 3)) : ⟪s • a + t • b, c⟫ = s * ⟪a, c⟫ +
 t * ⟪b, c⟫ := (w3a_l ..).trans (congrArg₂ _ (w3a_f ..) (w3a_f ..))
private lemma w3a_v {a b : EuclideanSpace ℝ (Fin 3)} (p : a 0 = b 0) (q : a 1 = b 1) (r : a 2 = b 2)
 : a = b := PiLp.ext fun | 0 => p | 1 => q | 2 => r
private lemma w3a_M a b c : crossVec a (crossVec b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c := by
 rw [inner3_eq, inner3_eq]; apply w3a_v <;> dsimp [crossVec, vec3_two] <;> ring1
private lemma w3a_z a : crossVec a a = 0 ∧ crossVec 0 a = 0 ∧ crossVec a 0 = 0 := by
 and_intros <;> apply w3a_v <;> dsimp [crossVec, vec3_two] <;> ring1
private lemma w3a_G a b c u : tripleProduct (c - b) (a - b) u = tripleProduct (b - a) (c - a) u :=
 by dsimp only [tripleProduct, PiLp.sub_apply]; ring1
end w3a_s
private lemma crossVec_props (a b c : EuclideanSpace ℝ (Fin 3)) : inner ℝ a (crossVec a b) = 0 ∧
  inner ℝ b (crossVec a b) = 0 ∧ inner ℝ c (crossVec a b) = tripleProduct c a b ∧ ‖crossVec a b‖ ^
  2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ a b ^ 2 ∧ crossVec b a = -crossVec a b ∧ crossVec (a - c) (b -
  c) = crossVec a b - crossVec a c + crossVec b c := by
 refine ⟨?_, ?_, ?_, ?_, w3a_v ?_ ?_ ?_, w3a_v ?_ ?_ ?_⟩ <;> simp only [norm3_sq_eq, inner3_eq,
  tripleProduct] <;> dsimp [crossVec, vec3_two] <;> ring1
private lemma tripleProduct_cyclic (a b c : EuclideanSpace ℝ (Fin 3)) : tripleProduct b c a =
  tripleProduct a b c ∧ tripleProduct c a b = tripleProduct a b c ∧ tripleProduct b a c =
  -tripleProduct a b c := by
 unfold tripleProduct; and_intros <;> ring1
private lemma w3a_i a b c : inner ℝ c (crossVec a b) = tripleProduct c a b := (crossVec_props
 ..).2.2.1
private lemma w3a_q a b c : tripleProduct c a b = tripleProduct a b c := (tripleProduct_cyclic
 ..).2.1
private lemma w3a_C a b c : tripleProduct b a c = -tripleProduct a b c := (tripleProduct_cyclic
 ..).2.2
private lemma w3a_D : (0 : ℝ) < 1 / 3 := by norm_num1
private lemma crossVec_onb_eq {e₁ p : EuclideanSpace ℝ (Fin 3)} (horth : Orthonormal ℝ ![e₁,
 crossVec p e₁, p]) : crossVec e₁ (crossVec p e₁) = p ∧ crossVec (crossVec p e₁) p = e₁ ∧
 tripleProduct e₁ (crossVec p e₁) p = 1 :=
 have h := w3a_y horth; have r := h.2.2.2.2.2; have q := w3a_g h.2.2.1
 have k : crossVec e₁ (crossVec p e₁) = p := by
  rw [w3a_M, w3a_g h.1, one_smul, w3a_d p, r, zero_smul, sub_zero]
 ⟨k, by
  rw [(crossVec_props p _ 0).2.2.2.2.1, w3a_M, r, zero_smul, q, one_smul, zero_sub, neg_neg], by
   rw [← w3a_q, ← w3a_i, k, q]⟩
private lemma sphere_inner_lt_one {x y : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
 (hxy : x ≠ y) : inner ℝ x y = 1 - ‖x - y‖ ^ 2 / 2 ∧ inner ℝ x y < 1 :=
 have e : _ = 1 - ‖x - y‖ ^ 2 / 2 := by rw [norm_sub_sq_real, hx, hy]; ring1
 ⟨e, e ▸ sub_lt_self 1 (half_pos (sq_pos_of_pos (norm_sub_pos_iff.2 hxy)))⟩
private lemma inner_le_hull {A : Finset (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3)}
 {h : ℝ} (hs : ∀ x ∈ A, inner ℝ x u ≤ h) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ convexHull ℝ (A :
 Set (EuclideanSpace ℝ (Fin 3)))) : inner ℝ y u ≤ h := convexHull_min hs (fun _ a _ b _ _ p q e =>
 (w3a_m ..).trans_le (w3a_K p q e a b)) hy
section w3a_s
open Finset Metric Pointwise RealInnerProductSpace
private lemma w3a_H {A : Finset _} {u : EuclideanSpace ℝ (Fin 3)} {y h} (s : ∀ x ∈ A, ⟪x, u⟫ = h) (c
 : y ∈ convexHull ℝ ↑A) : ⟪y, u⟫ = h :=
 (inner_le_hull (s · · |>.le) c).antisymm <| neg_le_neg_iff.1 ((w3a_n y u).symm.trans_le
  (inner_le_hull (fun x m => (s x m ▸ w3a_n x u).le) c))
private lemma w3a_N {A : Finset _} {u : EuclideanSpace ℝ (Fin 3)} {y h} (s : ∀ x ∈ A, ⟪x, u⟫ ≤ h)
 (i : y ∈ convexHull ℝ ↑A) (e : ⟪y, u⟫ = h) :
  y ∈ convexHull ℝ ↑(A.filter (⟪·, u⟫ = h)) := by
 obtain ⟨w, c, d, rfl⟩ := mem_convexHull'.1 i
 have z x (m : x ∈ A) (n : x ∉ A.filter (⟪·, u⟫ = h)) : w x = 0 := by_contra fun k => ((sum_lt_sum
  (fun a j => w3a_x (s a j) (c a j)) ⟨x, m, mul_lt_mul_of_pos_left ((s x m).lt_of_ne fun k => n
  (w3a_e m k)) ((c x m).lt_of_ne' k)⟩).trans_eq (by rw [← sum_mul, d, one_mul])).ne (by
   rw [← e, sum_inner]; exact sum_congr rfl fun _ _ => (w3a_f ..).symm)
 exact mem_convexHull'.2 ⟨w, fun x m => c x (w3a_c m).1, (sum_subset (filter_subset ..) z).trans d,
  sum_subset (filter_subset ..) fun x m n => (z x m n).symm ▸ zero_smul ..⟩
private lemma w3a_W {E} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
 [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)] (g : E
 →ₗ[ℝ] ℝ) {v} (h : g v ≠ 0) c : volume {x | g x = c} = 0 :=
 measure_mono_null (fun _ => mem_affineSpan ℝ (s := {c})) <| Measure.addHaar_affineSubspace _
  ((affineSpan ℝ {c}).comap g.toAffineMap) fun e =>
  let k x : g x = c := (AffineSubspace.mem_affineSpan_singleton ℝ ℝ).1 ((SetLike.ext_iff.1 e x).2
   ⟨⟩)
  h ((k v).trans ((k 0).symm.trans g.map_zero))
private lemma w3a_O {u : EuclideanSpace ℝ (Fin 3)} (h : u ≠ 0) c : volume {x | ⟪x, u⟫ = c} = 0 :=
 w3a_W ⟨⟨(⟪·, u⟫), (w3a_l · · u)⟩, (w3a_f · · u)⟩ (h <| inner_self_eq_zero.1 ·) c
private lemma w3a_j' (q : EuclideanSpace ℝ (Fin 3)) : volume {q} = 0 := measure_mono_null
 (fun _ => congrArg (⟪·, _⟫)) (w3a_O (u := .single 0 1) (one_ne_zero <| congrArg (· 0) ·) _)
private lemma w3a_I {E} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Finset E) :
 IsCompact (convexHull ℝ (A : Set E)) := A.finite_toSet.isCompact_convexHull ℝ
private lemma w3a_2 {F : Finset (EuclideanSpace ℝ (Fin 3))} {q x}
 (d : x ∈ convexHull ℝ (insert q (F : Set (EuclideanSpace ℝ (Fin 3))))) :
 x = q ∨ ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ z ∈ convexHull ℝ ↑F, x =
  (1 - t) • q + t • z := by
 obtain ⟨w, e, c, rfl⟩ := mem_convexHull'.1 (coe_insert q F ▸ d)
 rw [← add_sum_erase _ _ (mem_insert_self ..), erase_insert_eq_erase] at c ⊢
 set t := ∑ y ∈ F.erase q, w y; have g y (m : y ∈ F.erase q) := e y (mem_insert_of_mem
  (mem_of_mem_erase m)); have d := sum_nonneg g
 rw [eq_sub_of_add_eq c]; refine if h : t = 0 then .inl ?_ else .inr ⟨t, ⟨d.lt_of_ne' h, c ▸
  le_add_of_nonneg_left (e q (mem_insert_self ..))⟩, _, convexHull_mono (coe_subset.2 (erase_subset
  ..)) (mem_convexHull'.2 ⟨fun y => t⁻¹ * w y, fun y m => mul_nonneg (inv_nonneg.2 d) (g y m), by rw
  [← mul_sum, inv_mul_cancel₀ h], rfl⟩), by simp only [smul_sum, smul_smul, mul_inv_cancel_left₀ h]⟩
 rw [h, sub_zero, one_smul, sum_eq_zero fun y m => ((sum_eq_zero_iff_of_nonneg g).1 h y m).symm ▸
  zero_smul .., add_zero]
private def w3a_B (A : Finset (EuclideanSpace ℝ (Fin 3))) := ∃ o r, 0 < r ∧ ball o r ⊆ convexHull ℝ
 (A : Set (EuclideanSpace ℝ (Fin 3)))
private lemma w3a_J {x y : EuclideanSpace ℝ (Fin 3)} (a : ‖x‖ = 1) (b : ‖y‖ = 1) (h : x ≠ y) : 0 < 1
 - ⟪x, y⟫ := sub_pos.2 (sphere_inner_lt_one a b h).2
private lemma w3a_P {A u c} : w3a_B A → u ≠ 0 → (∀ x ∈ A, ⟪x, u⟫ = c) → False := fun ⟨o, _, p, b⟩
 h s => (measure_ball_pos _ o p).ne' (measure_mono_null (b.trans fun _ => w3a_H s) (w3a_O h c))
private lemma w3a_Q {u v} (c : u ≠ 0) (h : crossVec u v = 0) : v = (⟪u, v⟫ / ⟪u, u⟫) • u := by
 rw [div_eq_inv_mul, mul_smul, sub_eq_zero.1 ((w3a_M u u v).symm.trans (h.symm ▸ (w3a_z u).2.2)),
  inv_smul_smul₀ (inner_self_ne_zero.2 c)]
private lemma w3a_X {a b u} (h : u ≠ 0) (p : ⟪a, u⟫ = 0) (q : ⟪b, u⟫ = 0) : crossVec a b =
  (tripleProduct a b u / ⟪u, u⟫) • u := by
 rw [← w3a_q, ← w3a_i]; exact w3a_Q h (by
  rw [w3a_M, w3a_d b, q, w3a_d a, p, zero_smul, zero_smul, sub_self])
private lemma w3a_t {a b c u} (d : ‖u‖ = 1) (h : ⟪b, u⟫ = ⟪a, u⟫) (e : ⟪c, u⟫ = ⟪a, u⟫) : crossVec
 (b - a) (c - a) = tripleProduct (b - a) (c - a) u • u :=
 (w3a_X (w3a_r d) ((w3a_b ..).trans (sub_eq_zero.2 h)) ((w3a_b ..).trans (sub_eq_zero.2 e))).trans
  (congrArg (· • u) ((w3a_g d).symm ▸ div_one _))
private lemma w3a_R {a b u} (h : tripleProduct a b u ≠ 0) : crossVec a b ≠ 0 := fun e =>
 h ((w3a_q ..).symm.trans ((w3a_i ..).symm.trans (e.symm ▸ w3a_p u)))
private lemma w3a_3 {a b c} (h : crossVec (b - a) (c - a) ≠ 0) : a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ ({a, b, c}
 : Finset _).card = 3 :=
 have x : a ≠ b := (h <| by rw [·, sub_self, (w3a_z _).2.1])
 have y : b ≠ c := (h <| · ▸ (w3a_z _).1)
 have z : c ≠ a := (h <| by rw [·, sub_self, (w3a_z _).2.2])
 ⟨x, y, z, (card_insert_of_notMem fun m => (mem_insert.1 m).elim x (z <|
  mem_singleton.1 · |>.symm)).trans (by rw [card_pair y])⟩
private lemma w3a_4 {v : EuclideanSpace ℝ (Fin 3)} (h : v ≠ 0) : ∃ e ≠ 0, ⟪v, e⟫ = 0 :=
 let k := w3a_y (exists_unit_perp _ (w3a_u h)).2
 ⟨_, w3a_r k.1, (mul_eq_zero.1 ((w3a_f ..).symm.trans k.2.2.2.2.2)).resolve_left (inv_ne_zero
  (norm_ne_zero_iff.2 h))⟩
private noncomputable def w3a_T := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
 (.prodCongr (.refl _) .finTwoArrow)
private lemma w3a_5 : MeasurePreserving w3a_T := ((MeasurePreserving.id _).prod
 (volume_preserving_finTwoArrow _)).comp (volume_preserving_piFinSuccAbove _ 0)
private lemma w3a_6 {E} (i : MeasurableSet E) (a : ℝ × ℝ) {b h : ℝ} (e : b ≠ h) : volume {p : ℝ × ℝ
 × ℝ | let t := (h - b)⁻¹ * (p.1 - b); t ∈ Set.Ioo 0 1 ∧ t⁻¹ • (p.2 - (1 - t) • a) ∈ E} =
 .ofReal (1 / 3 * |b - h|) * volume E := open ENNReal Set in
 let f := ((h - b)⁻¹ * ·) ∘ (· - b)
 have c := (measurable_const_mul (h - b)⁻¹).comp (measurable_sub_const b)
 have k := c.comp (measurable_fst (β := ℝ × ℝ))
 have d := (measurable_id'.pow_const 2).ennreal_ofReal
 by
  rw [Measure.volume_eq_prod]; refine (Measure.prod_apply ((measurableSet_Ioo.preimage k).inter
   (i.preimage (k.inv.smul (measurable_snd.sub ((measurable_const.sub k).smul_const a)))))).trans
   ?_; trans ∫⁻ z, (Set.Ioo 0 1).indicator (fun t => .ofReal (t ^ 2) * volume E) (f z)
  · exact lintegral_congr fun z => if g : f z ∈ Set.Ioo 0 1 then (by
    rw [indicator_of_mem g, show Prod.mk z ⁻¹' _ = (· + -(1 - f z) • a) ⁻¹' (f z • E) from
     ext fun y => ⟨fun k => ⟨_, k.2, by
     change f z • ((f z)⁻¹ • (y - _)) = _; rw [smul_inv_smul₀ g.1.ne', sub_eq_add_neg, neg_smul]
     rfl⟩, fun ⟨_, m, (e : _ = y + _)⟩ => by
     refine ⟨g, ?_⟩; change (f z)⁻¹ • (y - (1 - f z) • a) ∈ E
     rwa [sub_eq_add_neg y, ← neg_smul, ← e, inv_smul_smul₀ g.1.ne']⟩,
     measure_preimage_add_right, Measure.addHaar_smul_of_nonneg _ g.1.le, Module.finrank_prod,
     Module.finrank_self, one_add_one_eq_two])
    else (measure_mono_null (fun _ k => g k.1) measure_empty).trans (indicator_of_notMem g _).symm
  rw [← lintegral_map ((d.mul_const _).indicator measurableSet_Ioo) c, ← Measure.map_map
   (measurable_const_mul _) (measurable_sub_const _),
  (measurePreserving_sub_right ..).map_eq, Real.map_volume_mul_left (inv_ne_zero (sub_ne_zero.2
   e.symm)), inv_inv, abs_sub_comm, lintegral_smul_measure, lintegral_indicator measurableSet_Ioo,
  lintegral_mul_const _ d, lintegral_sq_Ioo le_rfl zero_le_one, smul_eq_mul, ← mul_assoc, ←
   ofReal_mul (abs_nonneg _)]; congr 2; norm_num1; apply mul_comm
private noncomputable def w3a_w := Fintype.linearCombination ℝ (α := Fin 3) (M := EuclideanSpace ℝ
 (Fin 3))
private lemma w3a_7 a b c : ((WithLp.linearEquiv 2 ℝ _).toLinearMap.comp (w3a_w ![a, b, c])).det =
  tripleProduct a b c := by
 let d := Pi.basisFun ℝ (Fin 3); let M := (WithLp.linearEquiv 2 ℝ _).toLinearMap.comp
  (w3a_w ![a, b, c]); rw [← M.det_toMatrix d, Matrix.det_fin_three]
 have k i j : M.toMatrix d d i j = (![a, b, c] j) i := congrArg (· i)
  ((Fintype.linearCombination_apply_single ℝ ![a, b, c] j 1).trans (one_smul ..))
 simp only [k, tripleProduct, Matrix.cons_val]; ring1
private lemma w3a_8 o a b c (v : Fin 3 → ℝ) (d : ∀ i, 0 ≤ v i) (e : ∑ i, v i ≤ 1) : w3a_w ![a - o, b
 - o, c - o] v + o ∈ convexHull ℝ {o, a, b, c} :=
 (by ext; rw [w3a_w, Fintype.linearCombination_apply, Fin.sum_univ_three, Fin.sum_univ_four,
     Fin.sum_univ_three]; dsimp; ring1 :
  w3a_w ![a - o, b - o, c - o] v + o = ∑ i, ![1 - ∑ j, v j, v 0, v 1, v 2] i • ![o, a, b, c] i) ▸
 (convex_convexHull ℝ _).sum_mem (fun
  | 0, _ => sub_nonneg.2 e | 1, _ => d 0 | 2, _ => d 1 | 3, _ => d 2)
  (by rw [Fin.sum_univ_four, Fin.sum_univ_three]; dsimp; ring1)
  fun i _ => subset_convexHull ℝ _ (match i with
   | 0 => .inl rfl | 1 => .inr (.inl rfl) | 2 => .inr (.inr (.inl rfl))
   | 3 => .inr (.inr (.inr rfl)))
end w3a_s
private lemma volume_stdSimplex3 : volume {v : Fin 3 → ℝ | 0 < v 0 ∧ 0 < v 1 ∧ 0 < v 2 ∧ v 0 + v 1 +
  v 2 < 1} = ENNReal.ofReal (1 / 6) := open Set ENNReal in by
 rw [← mp_image_eq w3a_5 w3a_T.measurableEmbedding, ← (w3a_6 (isOpen_stdTriSet false).measurableSet
  0 one_ne_zero).trans (by
  rw [volume_stdTriSet, ← ofReal_mul (by norm_num1)]; congr 1; norm_num1 : _ = .ofReal (1 / 6))]
 congr 1; ext ⟨z, x, y⟩
 simp only [mem_image, show ⇑w3a_T = fun v => (v 0, v 1, v 2) from rfl, Prod.mk.injEq, mem_Ioo,
  stdTriSet, Bool.false_eq_true, ↓reduceIte, zero_sub, inv_neg, inv_one, neg_one_mul, neg_sub,
  smul_zero, sub_zero]; have k {a b c : ℝ} (d : 0 < 1 - a) : (1 - a)⁻¹ * b + (1 - a)⁻¹ * c < 1 ↔ a +
  b + c < 1 := by rw [← mul_add, inv_mul_lt_iff₀ d, mul_one, lt_sub_iff_add_lt', add_assoc]
 have g {a b : ℝ} (d : 0 < a) : 0 < a⁻¹ * b ↔ 0 < b := mul_pos_iff_of_pos_left (inv_pos.2 d)
 exact ⟨by
  rintro ⟨v, ⟨p, q, r, s⟩, rfl, rfl, rfl⟩
  have d := sub_pos.2 ((lt_add_of_pos_right _ (add_pos q r)).trans (add_assoc (v 0) .. ▸
   s)); exact ⟨⟨d, sub_lt_self 1 p⟩, (g d).2 q, (g d).2 r, (k d).2 s⟩,
  fun ⟨⟨d, l⟩, q, r, s⟩ => ⟨![z, x, y], ⟨(sub_lt_self_iff _).1 l, (g d).1 q, (g d).1 r, (k d).1 s⟩,
   rfl, rfl, rfl⟩⟩
private lemma volume_tetrahedron (o a b c : EuclideanSpace ℝ (Fin 3)) : volume (convexHull ℝ ({o, a,
 b, c} : Set (EuclideanSpace ℝ (Fin 3)))) = ENNReal.ofReal (|tripleProduct (a - o) (b - o) (c - o)|
 / 6) := open Set Finset ENNReal in
 let f := ![a - o, b - o, c - o]; let L := w3a_w f
 let S := {v : Fin 3 → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ 1}
 have j i : f i + o ∈ (· + o) '' (L '' S) := ⟨_, ⟨Pi.single i 1, ⟨fun _ => by
  rw [Pi.single_apply]; split; exacts [zero_le_one, le_rfl], (Fintype.sum_pi_single' ..).le⟩,
  (Fintype.linearCombination_apply_single ..).trans (one_smul ..)⟩, rfl⟩
 let d := LinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
 have k : convexHull ℝ {o, a, b, c} = (· + o) '' (L '' S) := Subset.antisymm (convexHull_min (by
   rintro x (rfl | rfl | rfl | rfl)
   exacts [⟨0, ⟨0, ⟨fun _ => le_rfl, (sum_nonpos fun _ _ => le_rfl).trans zero_le_one⟩, L.map_zero⟩,
   zero_add x⟩, sub_add_cancel x o ▸ j 0, sub_add_cancel x o ▸ j 1, sub_add_cancel x o ▸ j 2])
   (funext (add_comm o) ▸ ((show Convex ℝ S from fun u a v b s t p q e => ⟨fun i => add_nonneg
    (mul_nonneg p (a.1 i)) (mul_nonneg q (b.1 i)), by
    change ∑ i, (s * _ + t * _) ≤ 1; rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    exact w3a_K p q e a.2 b.2⟩).linear_image L).translate o))
  (by rintro _ ⟨_, ⟨v, h, rfl⟩, rfl⟩; exact w3a_8 o a b c v h.1 h.2)
 have j : volume S = .ofReal (1 / 6) := (measure_eq_measure_of_null_sdiff (t := S) (s := {v | 0 < v
  0 ∧ 0 < v 1 ∧ 0 < v 2 ∧ v 0 + v 1 + v 2 < 1}) (fun _ ⟨p, q, r, s⟩ => ⟨fun
   | 0 => p.le | 1 => q.le | 2 => r.le, (Fin.sum_univ_three _).trans_le s.le⟩) (measure_mono_null
    (fun v ⟨⟨g, s⟩, n⟩ =>
  if h : ∃ i, v i = 0 then .inl (mem_iUnion.2 h) else .inr (let u := (Fin.sum_univ_three v).symm;
  u.trans <| s.antisymm <| not_lt.1 fun l =>
   let p i := (g i).lt_of_ne' (h ⟨i, ·⟩); n ⟨p 0, p 1, p 2, u.trans_lt l⟩))
   (measure_union_null (measure_iUnion_null fun i => w3a_W (d i) (v := 1) one_ne_zero 0) (w3a_W (d
    0 + d 1 + d 2) (v := 1) (by norm_num1 : (1 : ℝ) + 1 + 1 ≠ 0) 1)))).symm.trans volume_stdSimplex3
 let M := (WithLp.linearEquiv 2 ℝ _).toLinearMap.comp L
 (congrArg _ (k.trans (image_add_right ..))).trans <| (measure_preimage_add_right ..).trans <|
  ((congrArg _ (image_comp _ M S)).trans <| (mp_image_eq (PiLp.volume_preserving_toLp _)
  (MeasurableEquiv.toLp 2 _).measurableEmbedding (s := M '' S)).trans
  (Measure.addHaar_image_linearMap volume M S)).trans <| by
  rw [w3a_7, j, ← ofReal_mul (abs_nonneg _), ← div_eq_mul_one_div]
private lemma ball_subset_tetrahedron {o a b c : EuclideanSpace ℝ (Fin 3)} (htp : tripleProduct (a -
  o) (b - o) (c - o) ≠ 0) : ∃ z : EuclideanSpace ℝ (Fin 3), ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆
  convexHull ℝ ({o, a, b, c} : Set (EuclideanSpace ℝ (Fin 3))) := open Set Finset Metric in by
 let W := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ); let e := (((W.toLinearMap.comp (w3a_w ![a - o, b - o,
  c - o])).equivOfDetNeZero (by rwa [w3a_7])).trans W.symm).toContinuousLinearEquiv
 obtain ⟨r, j, d⟩ := isOpen_iff.1 (isOpenMap_add_right o _ <| e.isOpenMap _ <| (isOpen_set_pi
  finite_univ fun _ _ => isOpen_Ioi).inter (isOpen_lt (continuous_finsetSum _ fun i _ =>
  continuous_apply i) continuous_const)) _ ⟨_, ⟨fun _ => 1 / 4, ⟨fun _ _ => (by
  norm_num1 : (0 : ℝ) < _), show ∑ _, _ < (1 : ℝ) by rw [Fin.sum_univ_three]; norm_num1⟩, rfl⟩, rfl⟩
 exact ⟨_, r, j, d.trans <| by
  rintro _ ⟨_, ⟨v, h, rfl⟩, rfl⟩; exact w3a_8 o a b c v (fun i => (h.1 i ⟨⟩).le) h.2.le⟩
private lemma exists_noncoplanar_of_polyVolume_pos {S : Finset (EuclideanSpace ℝ (Fin 3))} (hpos : 0
  < polyVolume S) : ∃ o ∈ S, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, tripleProduct (a - o) (b - o) (c - o) ≠ 0 :=
  by
 by_contra n; obtain ⟨o, h⟩ := S.nonempty_iff_ne_empty.2 (hpos.ne' <| by
  rw [·, polyVolume, Finset.coe_empty, convexHull_empty, measure_empty, ENNReal.toReal_zero])
 obtain ⟨v, a, b⟩ : ∃ v ≠ 0, ∀ x ∈ S, inner ℝ x v = inner ℝ o v := if c : ∃ a ∈ S, ∃ b ∈ S,
  crossVec (a - o) (b - o) ≠ 0 then c.elim fun a ⟨p, b, k⟩ => ⟨_, k.2, fun x m => sub_eq_zero.1 (by
  rw [← w3a_b, w3a_i, w3a_q]; exact by_contra (n ⟨o, h, a, p, b, k.1, x, m, ·⟩))⟩
  else if d : ∃ a ∈ S, a ≠ o then d.elim fun a ⟨p, g⟩ => let r := sub_ne_zero.2 g; (w3a_4 r).elim
   fun e k => ⟨e, k.1, fun x m => sub_eq_zero.1 <| by
    rw [← w3a_b, w3a_Q r (by_contra (c ⟨a, p, x, m, ·⟩)), w3a_f, k.2, mul_zero]⟩
  else ⟨.single 0 1, (one_ne_zero <| congrArg (· 0) ·), fun x m => by_contra (d ⟨x, m, ·⟩) ▸ rfl⟩
 exact hpos.ne' (by rw [polyVolume, measure_mono_null (fun _ => w3a_H b) (w3a_O a _),
  ENNReal.toReal_zero])
private noncomputable def unitNormalOf (a b c : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3)
 := ‖crossVec (b - a) (c - a)‖⁻¹ • crossVec (b - a) (c - a)
private def IsFacetNormal (A : Finset (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3)) (h
 : ℝ) : Prop := ‖u‖ = 1 ∧ (∀ x ∈ A, inner ℝ x u ≤ h) ∧ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, inner ℝ a u = h ∧
 inner ℝ b u = h ∧ inner ℝ c u = h ∧ crossVec (b - a) (c - a) ≠ 0
private noncomputable def facetsOf (A : Finset (EuclideanSpace ℝ (Fin 3))) : Finset (EuclideanSpace
  ℝ (Fin 3) × ℝ) := by
 classical exact ((A ×ˢ A) ×ˢ A).biUnion (fun t => let u := unitNormalOf t.1.1 t.1.2 t.2
  {(u, inner ℝ t.1.1 u), (-u, inner ℝ t.1.1 (-u))}) |>.filter fun p => IsFacetNormal A p.1 p.2
private lemma mem_facetsOf_iff {A : Finset (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)
 × ℝ} : p ∈ facetsOf A ↔ IsFacetNormal A p.1 p.2 :=
 open Finset in by classical
 rcases p with ⟨u, h⟩; refine ⟨(w3a_c · |>.2), fun k => w3a_e ?_ k⟩
 rcases k with ⟨q, -, a, A, b, B, c, C, o, f, g, r⟩
 have i := w3a_t q (f.trans o.symm) (g.trans o.symm)
 set t := tripleProduct (b - a) (c - a) u; have d : t ≠ 0 := (r <| by rw [i, ·, zero_smul])
 refine mem_biUnion.2 ⟨_, mk_mem_product (mk_mem_product A B) C, ?_⟩
 change _ = h at o; rw [unitNormalOf, i, norm_smul, Real.norm_eq_abs, q, mul_one, smul_smul, ← o]
 exact mem_insert.2 <| (abs_choice t).imp (fun e => by rw [e, inv_mul_cancel₀ d, one_smul]) fun e =>
  mem_singleton.2 (by rw [e, inv_neg, neg_mul, inv_mul_cancel₀ d, neg_one_smul, neg_neg])
private lemma ball_inner_le_of_supp {A : Finset (EuclideanSpace ℝ (Fin 3))} {o u : EuclideanSpace ℝ
 (Fin 3)} {r₀ h : ℝ} (hr₀ : 0 < r₀) (hbo : Metric.ball o r₀ ⊆ convexHull ℝ (A : Set (EuclideanSpace
 ℝ (Fin 3)))) (hu : ‖u‖ = 1) (hsupp : ∀ x ∈ A, inner ℝ x u ≤ h) : inner ℝ o u + r₀ ≤ h :=
 add_le_of_le_sub_left <| le_of_forall_lt_imp_le_of_dense fun c l => (le_max_right ..).trans <|
   le_sub_left_of_add_le <| by
  have m := inner_le_hull hsupp (hbo (show o + max 0 c • u ∈ _ by
   rw [Metric.mem_ball, dist_self_add_left, norm_smul, hu, mul_one, Real.norm_of_nonneg (le_max_left
    ..)]; exact max_lt hr₀ l))
  rwa [w3a_l, w3a_f, w3a_g hu, mul_one] at m
section w3a_s
open Finset Metric Real RealInnerProductSpace
private lemma w3a_k {A p} : p ∈ facetsOf A → IsFacetNormal A p.1 p.2 := mem_facetsOf_iff.1
private lemma w3a_o {A p x} (h : p ∈ facetsOf A) : x ∈ A → ⟪x, p.1⟫ ≤ p.2 := (w3a_k
 h).2.1 _
private lemma w3a_Y {A p q} {c : ℝ} (B : w3a_B A) (i : p ∈ facetsOf A) (h : q ∈ facetsOf A) (d :
  q.1 = c • p.1) (e : q.2 = c * p.2) : p = q := by
 obtain ⟨o, s, r, b⟩ := B; have f := w3a_k i; have g := w3a_k h
 rcases eq_or_eq_neg_of_abs_eq (by rw [← norm_eq_abs, ← mul_one ‖c‖, ← f.1, ← norm_smul, ← d, g.1])
  with rfl | rfl; · exact Prod.ext (one_smul ℝ p.1 ▸ d.symm) (one_mul p.2 ▸ e.symm)
 have k := add_le_add (ball_inner_le_of_supp r b f.1 f.2.1) (ball_inner_le_of_supp r b g.1 g.2.1)
 rw [d, e, neg_one_smul, neg_one_mul, w3a_n, add_add_add_comm, add_neg_cancel, zero_add,
  add_neg_cancel] at k; exact ((add_pos r r).not_ge k).elim
private lemma w3a_9 {A a b c p q} (B : w3a_B A) (n : crossVec (b - a) (c - a) ≠ 0) (i : p ∈ facetsOf
 A) (k : q ∈ facetsOf A) (d : ⟪a, p.1⟫ = p.2) (m : ⟪b, p.1⟫ = p.2) (l : ⟪c, p.1⟫ = p.2) (e : ⟪a,
 q.1⟫ = q.2) (r : ⟪b, q.1⟫ = q.2) (o : ⟪c, q.1⟫ = q.2) : p = q :=
 have j := w3a_t (w3a_k k).1 (r.trans e.symm) (o.trans e.symm)
 have h : q.1 = (_ / _) • p.1 := by
  rw [div_eq_inv_mul, mul_smul, ← w3a_t (w3a_k i).1 (m.trans d.symm) (l.trans d.symm), j,
   inv_smul_smul₀ (n <| by rw [j, ·, zero_smul])]
 w3a_Y B i k h (e.symm.trans ((congrArg _ h).trans ((w3a_a ..).trans (congrArg _ d))))
private lemma w3a_s {A u w p} (B : w3a_B A) (d : ‖u‖ = 1) (o : ‖w‖ = 1) (n : ⟪u, w⟫ = 0) (i : ∀ x ∈
 A, ⟪x, u⟫ ≤ ⟪p, u⟫) (k : ∀ z ∈ A, ⟪z, u⟫ = ⟪p, u⟫ → ⟪z - p, w⟫ ≤ 0) : ∃ M : ℝ, let v := M • u + w;
 v ≠ 0 ∧ (∀ x ∈ A, ⟪x, v⟫ ≤ ⟪p, v⟫) ∧
 ∃ z ∈ A, ⟪z, v⟫ = ⟪p, v⟫ ∧ ⟪z, u⟫ < ⟪p, u⟫ :=
 let h := ⟪p, u⟫
 ((A.filter (⟪·, u⟫ < h)).exists_max_image (fun x => ⟪x - p, w⟫ / (h - ⟪x, u⟫)) <|
  filter_nonempty_iff.2 <| by_contra fun a => w3a_P B (w3a_r d) fun x m => (i x m).antisymm
  (not_lt.1 (a ⟨x, m, ·⟩))).elim fun z j =>
 let M := ⟪z - p, w⟫ / (h - ⟪z, u⟫); have c := w3a_c j.1
 have d x : ⟪x, M • u + w⟫ - ⟪p, M • u + w⟫ = ⟪x - p, w⟫ - M * (h - ⟪x, u⟫) := by
  rw [w3a_j, w3a_j, w3a_a, w3a_a, w3a_b, add_sub_add_comm, ← mul_sub, ← neg_sub h, mul_neg,
   add_comm, ← sub_eq_add_neg]
 ⟨M, fun e => one_ne_zero <| by
   have r := congrArg (⟪w, ·⟫) e
   rwa [w3a_j, w3a_a, w3a_d u, n, mul_zero, zero_add, w3a_g o, w3a_p] at r, fun x m => sub_nonpos.1
   <| (d x).trans_le <| (i x m).lt_or_eq.elim (fun l
   => sub_nonpos.2 ((div_le_iff₀ (sub_pos.2 l)).1 (j.2 x (w3a_e m l))))
  fun e => by rw [e, sub_self, mul_zero, sub_zero]; exact k x m e, z, c.1,
  sub_eq_zero.1 (by rw [d, div_mul_cancel₀ _ (sub_pos.2 c.2).ne', sub_self]), c.2⟩
private lemma w3a_E {x y u} (c : x ≠ y) (d : ‖u‖ = 1) (h : ⟪y, u⟫ = ⟪x, u⟫) : Orthonormal ℝ ![‖y -
 x‖⁻¹ • (y - x), crossVec u (‖y - x‖⁻¹ • (y - x)), u] :=
 crossVec_orth_and_norm u _ d (w3a_u (sub_ne_zero.2 c.symm)) ((w3a_d ..).trans ((w3a_f ..).trans
  (mul_eq_zero_of_right _ ((w3a_b ..).trans (sub_eq_zero.2 h)))))
private lemma w3a_U x y z u : ⟪z - x, crossVec u (‖y - x‖⁻¹ • (y - x))⟫ = ‖y - x‖⁻¹ * tripleProduct
  (y - x) (z - x) u := by
 rw [w3a_i, ← w3a_q, ← w3a_i, w3a_f, w3a_i, ← w3a_q]
private lemma w3a_Z {A x y u} (B : w3a_B A) (o : x ∈ A) (E : y ∈ A) (j : ‖u‖ = 1) (d : x ≠ y) (D : ∀
 v ∈ A, ⟪v, u⟫ ≤ ⟪x, u⟫) (l : ⟪y, u⟫ = ⟪x, u⟫) (C : ∀ z ∈ A, ⟪z, u⟫ = ⟪x, u⟫ → tripleProduct (y - x)
 (z - x) u ≤ 0) : ∃ q z, (q, ⟪x, q⟫) ∈ facetsOf A ∧ z ∈ A ∧ ⟪y, q⟫ = ⟪x, q⟫ ∧ ⟪z, q⟫ = ⟪x, q⟫ ∧ ⟪z,
 u⟫ < ⟪x, u⟫ ∧ 0 < tripleProduct (y - x) (z - x) q ∧ ∀ v, crossVec (y - x) (v - x) = 0 → ⟪v, q⟫ =
 ⟪x, q⟫ :=
 have i := sub_ne_zero.2 d.symm; have c := inv_pos.2 (norm_pos_iff.2 i); have n := w3a_E d j l
 have k := w3a_y n; let w := crossVec u (‖y - x‖⁻¹ • (y - x))
 (w3a_s B j k.2.1 (w3a_d w u ▸ k.2.2.2.2.1) D fun z m e => (w3a_U ..).trans_le (w3a_F c.le
  (C z m e))).elim fun M ⟨a, f, z, r⟩ =>
 let v := M • u + w; let q := ‖v‖⁻¹ • v
 have j a (h : crossVec (y - x) (a - x) = 0) : ⟪a, q⟫ = ⟪x, q⟫ := sub_eq_zero.1 <| by
  rw [← w3a_b, w3a_Q i h, w3a_f, w3a_a, w3a_j, w3a_a, w3a_b y x u, l, (mul_eq_zero.1 ((w3a_f
   ..).symm.trans k.2.2.2.1)).resolve_left c.ne', sub_self, mul_zero, add_zero, mul_zero, mul_zero]
 have C : ⟪z - x, w⟫ = -(M * ⟪z - x, u⟫) := eq_neg_of_add_eq_zero_right (by
  rw [← w3a_a, ← w3a_j, w3a_b, r.2.1, sub_self])
 have d : 0 < tripleProduct (y - x) (z - x) q := (mul_pos_iff_of_pos_left c).1 <| by
  rw [show tripleProduct .. = ‖v‖⁻¹ * (M * tripleProduct _ _ u + tripleProduct _ _ w) by
   rw [← w3a_q, ← w3a_i, w3a_f, w3a_l, w3a_f, w3a_i, w3a_i, w3a_q _ _ u, w3a_q _ _ w],
   mul_left_comm, mul_add,
   mul_left_comm _ M, ← w3a_U, ← w3a_U, (crossVec_props _ w 0).2.2.2.2.1, (crossVec_onb_eq n).1,
   w3a_n, C, w3a_b]
  exact (mul_pos (mul_pos (inv_pos.2 (norm_pos_iff.2 a)) (add_pos_of_nonneg_of_pos (sq_nonneg M)
   one_pos)) (sub_pos.2 r.2.2)).trans_eq (by ring1)
 have i := (w3a_a ..).trans (r.2.1 ▸ (w3a_a ..).symm); have c := j y (w3a_z _).1
 ⟨q, z, mem_facetsOf_iff.2 ⟨w3a_u a, (w3a_L <| f · ·), x, o, y, E, z, r.1, rfl, c, i, w3a_R
  d.ne'⟩, r.1, c, i, r.2.2, d, j⟩
private lemma w3a_i' {A y w} (D : w3a_B A) (M : y ∈ convexHull ℝ ↑A) (i : ‖w‖ = 1)
 (j : ∀ x ∈ A, ⟪x, w⟫ ≤ ⟪y, w⟫) : ∃ p ∈ facetsOf A, ⟪y, p.1⟫ = p.2 := by
 have C := w3a_N j M rfl; obtain ⟨a, n⟩ := coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨y, C⟩)
 obtain ⟨l, d⟩ := w3a_c n
 obtain ⟨u, i, j, b, r, f, p, q⟩ : ∃ u, ‖u‖ = 1 ∧ (∀ x ∈ A, ⟪x, u⟫ ≤ ⟪y, u⟫) ∧ ∃ b ∈ A, a ≠ b ∧
   ⟪a, u⟫ = ⟪y, u⟫ ∧ ⟪b, u⟫ = ⟪y, u⟫ := if h : ∃ b ∈ A, a ≠ b ∧ ⟪b, w⟫ = ⟪y, w⟫ then
   h.elim fun b g => ⟨w, i, j, b, g.1, g.2.1, d, g.2.2⟩ else by
  have E {x} m e : x = a := by_contra (h ⟨x, m, Ne.symm ·, e⟩)
  rcases Set.mem_singleton_iff.1 ((convexHull_singleton a).subset (convexHull_mono
   (fun _ m => E (w3a_c m).1 (w3a_c m).2) C)) with rfl
  have k := w3a_y (exists_unit_perp w i).2
  obtain ⟨_, g, f, b, q⟩ := w3a_s D i k.1 k.2.2.2.2.2 j fun _ m e => by
   rw [E m e, sub_self, inner_zero_left]
  exact ⟨_, w3a_u g, (w3a_L <| f · ·), b, q.1, (q.2.2.ne <| · ▸ rfl), rfl,
   (w3a_a ..).trans (q.2.1 ▸ (w3a_a ..).symm)⟩
 by_cases h : ∃ c ∈ A, ⟪c, u⟫ = ⟪y, u⟫ ∧ crossVec (b - a) (c - a) ≠ 0
 · exact h.elim fun c g => ⟨(u, _), mem_facetsOf_iff.2 ⟨i, j, a, l, b, r, c, g.1, p, q, g.2.1,
   g.2.2⟩, rfl⟩
 have k x m e := by_contra (h ⟨x, m, e, ·⟩)
 obtain ⟨_, _, g⟩ := w3a_Z D l r i f (j · · |>.trans_eq p.symm) (q.trans p.symm) fun x m e =>
  (by_contra (w3a_R · <| k x m (e.trans p))).le
 exact ⟨_, g.1, w3a_H (fun x m => let o := w3a_c m; g.2.2.2.2.2.2 x (k x o.1 o.2)) (w3a_N j M rfl)⟩
end w3a_s
private lemma convexHull_eq_iInter_facetsOf {A : Finset (EuclideanSpace ℝ (Fin 3))} {o :
 EuclideanSpace ℝ (Fin 3)} {r₀ : ℝ} (hr₀ : 0 < r₀) (hbo : Metric.ball o r₀ ⊆ convexHull ℝ (A : Set
 (EuclideanSpace ℝ (Fin 3)))) : convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 3))) = ⋂ p ∈ facetsOf
 A, {x | inner ℝ x p.1 ≤ p.2} := open Metric Set in
 let K := convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 3)))
 Subset.antisymm (subset_iInter₂ fun p m _ => inner_le_hull fun _ => w3a_o m) fun z Z =>
  by_contra fun k => by
  let g (s : ℝ) := o + s • (z - o)
  have j : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  let T := {s ∈ Icc (0 : ℝ) 1 | g s ∈ K}; have i : BddAbove T := ⟨1, fun _ h => h.1.2⟩
  have C := mem_interior.2 ⟨_, hbo, isOpen_ball, mem_ball_self hr₀⟩
  have d : sSup T ∈ T := (isClosed_Icc.inter ((w3a_I A).isClosed.preimage j)).csSup_mem
   ⟨0, ⟨le_rfl, zero_le_one⟩, show o + (0 : ℝ) • _ ∈ K by
    rw [zero_smul, add_zero]; exact hbo (mem_ball_self hr₀)⟩ i
  let t := sSup T; let y := g t
  have n : t < 1 := d.1.2.lt_of_ne fun e => k (by
   rw [← add_sub_cancel o z, ← one_smul ℝ (z - o)]; exact e ▸ d.2)
  obtain ⟨f, l⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ _).interior
   isOpen_interior fun E => (Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsGT n) <|
    nhdsWithin_le_nhds <| j.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds E))).elim
    fun _ h => h.1.1.not_ge (le_csSup i ⟨⟨d.1.1.trans h.1.1.le, h.1.2.le⟩, interior_subset h.2⟩)
  let B := EuclideanSpace.basisFun (Fin 3) ℝ; let v := WithLp.toLp 2 (f ∘ B)
  have i x : f x = inner ℝ x v := by
   conv_lhs => rw [← B.sum_repr x, map_sum]
   simp only [Fin.sum_univ_three, map_smul, smul_eq_mul, inner3_eq]; rfl
  have E : v ≠ 0 := ((l o C).ne <| by rw [i, i, ·, w3a_p, w3a_p]); let w := ‖v‖⁻¹ • v
  have j x (m : x ∈ A) : inner ℝ x w ≤ inner ℝ y w := w3a_L <| by
   rw [← i, ← i]; exact ((isClosed_le f.continuous continuous_const).closure_subset_iff.2 fun _ k =>
    (l _ k).le) ((convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior ⟨o, C⟩ ▸
    subset_closure (subset_convexHull ℝ _ m))
  obtain ⟨p, h, e⟩ := w3a_i' ⟨o, r₀, hr₀, hbo⟩ d.2 (w3a_u E) j
  exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ((lt_add_of_pos_right _ hr₀).trans_le
   (ball_inner_le_of_supp hr₀ hbo (w3a_k h).1 fun _ => w3a_o h)) (sub_pos.2 n))
   (w3a_x (mem_iInter₂.1 Z p h) d.1.1)).ne' (by rw [← e, w3a_l, w3a_f, w3a_b]; ring1)
private noncomputable def facetSet (A : Finset (EuclideanSpace ℝ (Fin 3))) (p : EuclideanSpace ℝ
 (Fin 3) × ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := by classical
 exact convexHull ℝ ((A.filter fun x => inner ℝ x p.1 = p.2) : Set (EuclideanSpace ℝ (Fin 3)))
private noncomputable def facetArea (A : Finset (EuclideanSpace ℝ (Fin 3))) (p : EuclideanSpace ℝ
 (Fin 3) × ℝ) : ℝ :=
 if hu : ‖p.1‖ = 1 then
  let e₁ := (exists_unit_perp p.1 hu).1
  let e₂ := crossVec p.1 e₁
  (volume {w : ℝ × ℝ | w.1 • e₁ + w.2 • e₂ + p.2 • p.1 ∈ facetSet A p}).toReal
 else 0
private lemma facetArea_pos_and_pyramid {A : Finset (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace
 ℝ (Fin 3) × ℝ} (hp : p ∈ facetsOf A) (q : EuclideanSpace ℝ (Fin 3)) : 0 < facetArea A p ∧ volume
 (convexHull ℝ (insert q (facetSet A p))) = ENNReal.ofReal ((1 / 3 : ℝ) * facetArea A p * |inner ℝ q
 p.1 - p.2|) ∧ volume {x | ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ z ∈ facetSet A p, x = (1 - t) • q + t • z} =
 ENNReal.ofReal ((1 / 3 : ℝ) * facetArea A p * |inner ℝ q p.1 - p.2|) := open Set ENNReal in
 have u := (w3a_k hp).1; let t := exists_unit_perp p.1 u; let e := t.1; let d := crossVec p.1 e
 let o x := (inner ℝ x e, inner ℝ x d); let F := facetSet A p
 have I s t x y : o (s • x + t • y) = s • o x + t • o y := Prod.ext (w3a_m ..) (w3a_m ..)
 let E := {w : ℝ × ℝ | w.1 • e + w.2 • d + p.2 • p.1 ∈ F}
 have D {z} (m : z ∈ F) : inner ℝ z p.1 = p.2 := w3a_H (fun _ => (w3a_c · |>.2)) m
 have K : E = o '' F := ext fun ⟨r, s⟩ => ⟨fun h => ⟨_, h, let l := onb_lin t.2 r s p.2; Prod.ext
  l.1 l.2.1⟩, by rintro ⟨x, m, ⟨⟩⟩; change _ ∈ F; rwa [← D m, ← onb_expand t.2 x]⟩
 have H : IsCompact E := K ▸ (w3a_I _).image ((continuous_id.inner continuous_const).prodMk
  (continuous_id.inner continuous_const))
 let P q := {x | ∃ t ∈ Ioo 0 1, ∃ z ∈ F, x = (1 - t) • q + t • z}
 let R q := ENNReal.ofReal (1 / 3 * facetArea A p * |inner ℝ q p.1 - p.2|)
 have N := w3a_O (w3a_r u) p.2
 have L q : volume (convexHull ℝ (insert q F)) = R q ∧ volume (P q) = R q :=
  have G {t y} (m : y ∈ F) : inner ℝ ((1 - t) • q + t • y) p.1 = inner ℝ q p.1 + (p.2 - inner ℝ q
   p.1) * t := by rw [w3a_m, D m, one_sub_mul, sub_add_eq_add_sub, add_sub_assoc, ← mul_sub,
   mul_comm t]
  have O : volume (P q) = R q := if C : inner ℝ q p.1 = p.2 then (measure_mono_null (fun _ h =>
   h.elim fun _ h => h.2.elim fun _ h => h.2 ▸ (G h.1).trans (by
    rw [C, sub_self, zero_mul, add_zero]))
    N).trans (by dsimp only [R]; rw [C, sub_self, abs_zero, mul_zero, ofReal_zero])
   else by
    have J := sub_ne_zero.2 (Ne.symm C); have k := w3a_y t.2; obtain ⟨B, Q⟩ := onbOf3
     ((crossVec_onb_eq t.2).2.1 ▸ crossVec_orth_and_norm _ _ k.2.1 u k.2.2.2.2.1); let M :=
     B.repr.toHomeomorph.toMeasurableEquiv.trans ((MeasurableEquiv.toLp 2 _).symm.trans w3a_T)
    have S x : M x = (inner ℝ x p.1, o x) :=
     have j i : B.repr x i = inner ℝ x (![p.1, e, d] i) := by rw [B.repr_apply_apply, Q, w3a_d]
     Prod.ext (j 0) (Prod.ext (j 1) (j 2))
    rw [← mp_image_eq (f := M) (w3a_5.comp
     ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).comp B.repr.measurePreserving))
     M.measurableEmbedding, show R q = _ * volume E by
      dsimp only [R]
      rw [mul_right_comm, facetArea, dif_pos u, ofReal_mul (mul_nonneg w3a_D.le (abs_nonneg _)),
       ofReal_toReal H.measure_lt_top.ne],
     ← w3a_6 H.isClosed.measurableSet (o q) C]
    refine congrArg volume (ext fun ⟨z, w⟩ => ?_)
    simp only [P, K, mem_image, S, Prod.mk.injEq]; exact ⟨by
     rintro ⟨_, ⟨t, g, y, m, rfl⟩, rfl, rfl⟩; rw [mem_ofPred_eq, G m, add_sub_cancel_left,
      inv_mul_cancel_left₀ J, I, add_sub_cancel_left, inv_smul_smul₀ g.1.ne']; exact ⟨g, y, m, rfl⟩,
     fun ⟨g, y, m, o⟩ => ⟨_, ⟨_, g, y, m, rfl⟩, by
      rw [G m, mul_inv_cancel_left₀ J, add_sub_cancel], by
       dsimp only at o ⊢; rw [I, o, smul_inv_smul₀ g.1.ne', add_sub_cancel]⟩⟩
  ⟨(measure_eq_measure_of_null_sdiff (s := P q) (fun _ ⟨t, g, z, m, r⟩ => r ▸ (convex_convexHull ℝ
   _) (subset_convexHull ℝ _ (mem_insert ..)) (subset_convexHull ℝ _ (mem_insert_of_mem _ m))
   (sub_nonneg.2 g.2.le) g.1.le (sub_add_cancel ..)) (measure_mono_null (fun x ⟨G, n⟩ => (w3a_2
   (convexHull_min (insert_subset (subset_convexHull ℝ _ (mem_insert ..)) (convexHull_mono
   (subset_insert ..))) (convex_convexHull ℝ _) G)).elim .inl fun ⟨t, ⟨o, C⟩, z, m, r⟩ =>
   C.lt_or_eq.elim (fun l => (n ⟨t, ⟨o, l⟩, z, m, r⟩).elim)
   fun e => .inr (by rw [r, e, one_smul, sub_self, zero_smul, zero_add]; exact D m))
   (measure_union_null (w3a_j' q) N))).symm.trans O, O⟩
 have J : 0 < facetArea A p := by
  obtain ⟨_, _, a, N, b, I, c, K, o, G, D, H⟩ := w3a_k hp
  let d := a + p.1; have C {x} h f : x ∈ insert d F := .inr (subset_convexHull ℝ _ (w3a_e h f))
  refine pos_of_mul_pos_right (ofReal_pos.1 ((ofReal_pos.2 (div_pos (b := 6) (abs_pos.2 fun
   g : tripleProduct _ _ (d - a) = 0 => H (by
   rw [add_sub_cancel_left] at g; rw [w3a_t u (G.trans o.symm) (D.trans o.symm), g, zero_smul])) (by
   norm_num1))).trans_le ?_)) w3a_D.le
  simpa only [d, volume_tetrahedron, (L d).1, R, w3a_l, o, w3a_g u, add_sub_cancel_left, abs_one,
   mul_one] using measure_mono (μ := volume) (t := convexHull ℝ (insert d F))
   (convexHull_mono (s := {a, b, c, d})
   <| by rintro _ (rfl | rfl | rfl | rfl); exacts [C N o, C I G, C K D, .inl rfl])
 ⟨J, L q⟩
private lemma w3a_V {A p} (h : p ∈ facetsOf A) : 0 < facetArea A p := (facetArea_pos_and_pyramid h
 0).1
private lemma polyVolume_insert_beyond_beneath {A : Finset (EuclideanSpace ℝ (Fin 3))} {o :
 EuclideanSpace ℝ (Fin 3)} {r₀ : ℝ} (hr₀ : 0 < r₀) (hbo : Metric.ball o r₀ ⊆ convexHull ℝ (A : Set
 (EuclideanSpace ℝ (Fin 3)))) (q : EuclideanSpace ℝ (Fin 3)) :
 let vis := (facetsOf A).filter fun p => p.2 < inner ℝ q p.1
 polyVolume (insert q A) = polyVolume A + (1 / 3 : ℝ) * ∑ p ∈ vis, facetArea A p * (inner ℝ q p.1 -
  p.2) := open Finset ENNReal Set Function in
 let F := facetsOf A; let V := F.filter fun p => p.2 < inner ℝ q p.1
 let K := convexHull ℝ (A : Set _); have D := convexHull_eq_iInter_facetsOf hr₀ hbo
 have u {x} (m : x ∈ K) {p} (h : p ∈ F) : inner ℝ x p.1 ≤ p.2 := mem_iInter₂.1 (D.subset m) p h
 let j (p : _ × ℝ) := inner ℝ q p.1 - p.2
 have i {r} (m : r ∈ V) : 0 < j r := sub_pos.2 (w3a_c m).2
 let d p x := (inner ℝ q p.1 - inner ℝ x p.1) / j p; let B p x := q + (d p x)⁻¹ • (x - q)
 let Q p := {x | d p x ∈ Set.Ioo 0 1 ∧ B p x ∈ facetSet A p}
 have U {p x} (h : 0 < d p x) : x = (1 - d p x) • q + d p x • B p x := by
  dsimp only [B]; rw [smul_add, smul_inv_smul₀ h.ne', sub_smul, one_smul, ← add_assoc,
   sub_add_cancel, add_sub_cancel]
 have J {p r x} (h : 0 < d p x) (m : r ∈ V) : inner ℝ (B p x) r.1 ≤ r.2 ↔ d p x ≤ d r x := by
  rw [w3a_l, w3a_f, w3a_b, ← neg_sub (inner ℝ q r.1), mul_neg, ← sub_eq_add_neg, sub_le_comm,
   le_inv_mul_iff₀' h, le_div_iff₀' (i m)]
 have O p : MeasurableSet (Q p) :=
  have c : Continuous _ := (continuous_const.sub (continuous_id.inner continuous_const)).div_const
   _; (isOpen_Ioo.preimage c).measurableSet.inter ((w3a_I _).isClosed.measurableSet.preimage
   (measurable_const.add (c.measurable.inv.smul (measurable_id.sub_const q))))
 have E : K ⊆ _ := convexHull_mono (Set.subset_insert ..)
 have C {p z} (m : z ∈ facetSet A p) : z ∈ K := convexHull_mono (coe_subset.2 (filter_subset ..)) m
 have W : (V : Set _).Pairwise (onFun (AEDisjoint _) Q) := fun p a r b k =>
  let w := j p • r.1 - j r • p.1
  measure_mono_null (fun x ⟨f, g⟩ => show inner ℝ x w = inner ℝ q w by
   have e := (div_eq_div_iff (i a).ne' (i b).ne').1 (((J f.1.1 b).1 (u (C f.2) (w3a_c
    b).1)).antisymm ((J g.1.1 a).1 (u (C g.2) (w3a_c a).1)))
   rw [eq_comm, ← sub_eq_zero, ← w3a_b, inner_sub_right, w3a_a, w3a_a, w3a_b, w3a_b, mul_comm (j p),
    mul_comm (j r), sub_eq_zero]; exact e.symm)
   (w3a_O (fun G => k <| have c : r.1 = (j r / j p) • p.1 := (by
     rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.1 G, inv_smul_smul₀ (i a).ne']);
    w3a_Y ⟨_, _, hr₀, hbo⟩ (w3a_c a).1 (w3a_c b).1 c <| sub_right_inj.1 <|
     (div_mul_cancel₀ (j r) (i a).ne').symm.trans <| (mul_sub ..).trans <|
     congrArg (· - _) ((congrArg (inner ℝ q) c).trans (w3a_a ..)).symm) _)
 let S {x} h : x ∈ K := D.superset (mem_iInter₂.2 h)
 have N p (m : p ∈ V) := mul_nonneg (w3a_V (w3a_c m).1).le (i m).le
 have M (t : ℝ) z : (1 - t) • q + t • z - q = t • (z - q) := by
  rw [sub_smul, one_smul, sub_add_eq_add_sub, sub_right_comm, add_sub_cancel_left, ← smul_sub]
 have X := measure_eq_measure_of_null_sdiff (s := K ∪ ⋃ p ∈ V, Q p) (union_subset E <|
  iUnion₂_subset fun _ _ _ k => U k.1.1 ▸ (convex_convexHull ℝ _) (subset_convexHull ℝ _
  (Set.mem_insert ..)) (E (C k.2)) (sub_nonneg.2 k.1.2.le) k.1.1.le (sub_add_cancel ..)) <|
  measure_mono_null (fun x ⟨m, n⟩ => (w3a_2 m).resolve_right
  fun ⟨b, ⟨E, C⟩, y, G, I⟩ => n <| .inr <| by
   obtain ⟨p, m, g⟩ : ∃ p ∈ F, p.2 < inner ℝ x p.1 := by_contra fun h => n (.inl (S fun p m =>
    not_lt.1 (h ⟨p, m, ·⟩)))
   have H : p ∈ V := w3a_e m (lt_of_not_ge fun l => g.not_ge <| (I ▸ w3a_m .. ).trans_le (w3a_K
    (sub_nonneg.2 C) E.le (sub_add_cancel ..) l (u G m)))
   obtain ⟨a, D, L⟩ := V.exists_min_image (d · x) ⟨p, H⟩; have T := (w3a_c D).1
   have P : b ≤ d a x := (le_div_iff₀ (i D)).2 <| by
    rw [I, w3a_m, one_sub_mul, sub_add_eq_sub_sub, sub_sub_self, ← mul_sub]
    exact w3a_x (sub_le_sub_left (u G T) _) E.le
   have C := E.trans_le P; let s := b / d a x
   exact mem_biUnion D ⟨⟨C, (L p H).trans_lt ((div_lt_one (i H)).2 (sub_lt_sub_left g _))⟩, by
    rw [facetSet, filter_congr_decidable]
    exact w3a_N (fun _ => w3a_o T) (S fun r k => if H : r ∈ V then (J C H).2 (L r H) else by
     rw [show B a x = (1 - s) • q + s • y by
      dsimp only [B]; rw [(I ▸ M .. : x - q = _), smul_smul, ← div_eq_inv_mul, smul_sub,
       sub_smul, one_smul, add_sub_left_comm, add_comm (s • y)], mem_ofPred_eq, w3a_m]
     exact w3a_K (sub_nonneg.2 ((div_le_one C).2 P)) (div_nonneg E.le C.le) (sub_add_cancel ..)
      (not_lt.1 fun h => H (w3a_e k h)) (u G k))
     (by rw [w3a_l, w3a_f, w3a_b, ← neg_sub (inner ℝ q a.1), inv_div, mul_neg, div_mul_cancel₀ _
      ((div_pos_iff_of_pos_right (i D)).1 C).ne', ← sub_eq_add_neg, sub_sub_self])⟩)
   (w3a_j' q)
 have E : ∑ p ∈ V, volume (Q p) = .ofReal (1 / 3 * ∑ p ∈ V, facetArea A p * j p) := by
  rw [mul_sum, ofReal_sum_of_nonneg fun _ m => mul_nonneg w3a_D.le (N _ m)]
  exact sum_congr rfl fun p m => by
   rw [← mul_assoc, ← abs_of_pos (i m), ← (facetArea_pos_and_pyramid (w3a_c m).1 q).2.2]
   exact congrArg volume <| ext fun x => ⟨fun k => ⟨_, k.1, _, k.2, U k.1.1⟩, fun ⟨t, g, z, k, e⟩ =>
    have j : d p x = t := (div_eq_iff (i m).ne').2 (by
     rw [e, w3a_m, w3a_H (fun _ => (w3a_c · |>.2)) k, one_sub_mul, sub_add_eq_sub_sub, sub_sub_self,
      ← mul_sub, mul_comm])
    ⟨j ▸ g, show q + (d p x)⁻¹ • _ ∈ _ by
     rwa [j, e, M, inv_smul_smul₀ g.1.ne', add_sub_cancel]⟩⟩
 by
  rw [polyVolume, coe_insert, ← X, measure_union (disjoint_iUnion₂_right.2 fun p m =>
   disjoint_left.2 fun _ B k => ((sub_lt_sub_iff_left _).1 ((div_lt_one (i m)).1 k.1.2)).not_ge (u B
   (w3a_c m).1)) (V.measurableSet_biUnion fun _ _ => O _), measure_biUnion_finset₀ W fun _ _ => (O
   _).nullMeasurableSet, E, toReal_add (w3a_I A).measure_lt_top.ne ofReal_ne_top, toReal_ofReal
   (mul_nonneg w3a_D.le (sum_nonneg N)), polyVolume]
private lemma w3a_0 {S} (h : 0 < polyVolume S) : w3a_B S :=
 let ⟨_, a, _, b, _, c, _, d, t⟩ := exists_noncoplanar_of_polyVolume_pos h
 (ball_subset_tetrahedron t).imp fun _ => .imp fun _ p => ⟨p.1, p.2.trans (convexHull_mono
  <| by rintro _ (rfl | rfl | rfl | rfl); exacts [a, b, c, d])⟩
/-- For every `n >= 4`, there exists an `n`-point subset of the unit sphere attaining the maximum
convex-hull volume among all `n`-point subsets of the unit sphere, and its volume is strictly
positive. -/
theorem exists_maxVolumeInscribed (n : ℕ) (hn : 4 ≤ n) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin 3)), IsMaxVolumeInscribed n S ∧ 0 < polyVolume S :=
  open Finset Metric ENNReal Set in by
 let g (i : Fin n) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (match i.1 with
  | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1] | _ => ![-1, 0, 0])
 have A : g ∈ univ.pi fun _ => sphere 0 1 := fun ⟨i, _⟩ _ => mem_sphere_zero_iff_norm.2 (by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm3_sq_eq]
  rcases i with _ | _ | _ | _ <;> (simp only [g, Matrix.cons_val]; norm_num1))
 have u (f : Fin n → EuclideanSpace ℝ (Fin 3)) := (finite_range f).isCompact_convexHull ℝ
 obtain ⟨f, c⟩ := (show UpperSemicontinuousOn (fun f => (volume (convexHull ℝ (range f))).toReal) _
  from fun f _ _ l => by
  have b s : volume (thickening s _) ≠ ⊤ := (u f).isBounded.thickening.measure_lt_top.ne
  obtain ⟨r, j⟩ := Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin (((tendsto_toReal
   (u f).measure_lt_top.ne).comp (tendsto_measure_thickening_of_isClosed ⟨1, one_pos, b 1⟩
   (u f).isClosed)).eventually (gt_mem_nhds l)))
  exact mem_of_superset (nhdsWithin_le_nhds (ball_mem_nhds f j.1)) fun h d => (toReal_mono (b r)
   <| measure_mono <| convexHull_min (range_subset_iff.2 fun i => mem_thickening_iff.2 ⟨f i,
   subset_convexHull ℝ _ ⟨i, rfl⟩, (dist_le_pi_dist h f i).trans_lt d⟩) ((convex_convexHull ℝ
   _).thickening r)).trans_lt j.2).exists_isMaxOn ⟨g, A⟩
  (isCompact_univ_pi fun _ => isCompact_sphere 0 1)
 let S := Finset.univ.image f
 have o x (m : x ∈ S) : ‖x‖ = 1 := (mem_image.1 m).elim fun i h => h.2.symm ▸
  mem_sphere_zero_iff_norm.1 (c.1 i ⟨⟩); let k m : Fin n := ⟨m % 4, by omega⟩
 have B : 0 < polyVolume S := (show 0 < (volume (convexHull ℝ {g (k 0), g (k 1), g (k 2),
   g (k 3)})).toReal by
   rw [volume_tetrahedron, show tripleProduct .. = -2 by
    simp only [tripleProduct, k, g, PiLp.sub_apply, Matrix.cons_val]; norm_num1]
   rw [toReal_ofReal] <;> norm_num1).trans_le ((toReal_mono (u g).measure_lt_top.ne
  (measure_mono (convexHull_mono <| by
   rintro _ (rfl | rfl | rfl | rfl)
   exacts [⟨k 0, rfl⟩, ⟨k 1, rfl⟩, ⟨k 2, rfl⟩, ⟨k 3, rfl⟩]))).trans
  (by rw [polyVolume, coe_image, coe_univ, image_univ]; exact c.2 A))
 have u T (h : IsInscribedPointSet n T) : polyVolume T ≤ polyVolume S := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe T ▸ h.1)).symm
  rw [polyVolume, polyVolume, coe_image, coe_univ, image_univ,
   ← (e.surjective.range_comp _).trans Subtype.range_coe]; exact c.2 fun i _ =>
   mem_sphere_zero_iff_norm.2 (h.2 _ (e i).2)
 refine ⟨S, ⟨⟨(card_image_le.trans_eq (card_fin n)).antisymm <| not_lt.1 fun l => ?_, o⟩, u⟩, B⟩
 obtain ⟨T, c⟩ := pad_inscribed_to_card l.le o; obtain ⟨_, _, k⟩ := w3a_0 B
 obtain ⟨q, j⟩ := exists_mem_notMem_of_card_lt_card (l.trans_eq c.2.1.symm)
 have C {x} (m : x ∈ S) := sub_pos.1 (w3a_J (o x m) (c.2.2 q j.1) (j.2 <| · ▸ m))
 obtain ⟨p, A⟩ : ∃ p ∈ facetsOf S, p.2 < inner ℝ q p.1 := by_contra fun a => by
  have r := w3a_N (fun _ m => (C m).le) (convexHull_eq_iInter_facetsOf k.1 k.2 ▸ mem_iInter₂.2 fun
   p m => not_lt.1 (a ⟨p, m, ·⟩)) (w3a_g (c.2.2 q j.1))
  rwa [filter_false_of_mem fun _ m => (C m).ne, coe_empty, convexHull_empty] at r
 exact ((toReal_mono (w3a_I T).measure_lt_top.ne (measure_mono (convexHull_mono (coe_subset.2
  (insert_subset j.1 c.1))))).trans (u T c.2)).not_gt (by
   rw [← polyVolume, polyVolume_insert_beyond_beneath k.1 k.2]
   exact lt_add_of_pos_right _ (mul_pos w3a_D (sum_pos (fun _ m => mul_pos (w3a_V (w3a_c m).1)
    (sub_pos.2 (w3a_c m).2)) ⟨p, w3a_e A.1 A.2⟩)))
private lemma sphere_three_not_collinear {a b c : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (hb :
  ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : crossVec (b - a) (c - a) ≠ 0
  := fun i => by
 have d := sub_ne_zero.2 hab.symm; set t := _; have h : c - a = t • (b - a) := w3a_Q d i
 have k {x} (u : ‖x‖ = 1) : inner ℝ (x - a) (x + a) = 0 := by
  rw [w3a_b, w3a_j, w3a_j, w3a_g u, w3a_g ha, w3a_d a x, add_comm 1, sub_self]
 have p := k hc; rw [show c + a = (t - 1) • (b - a) + (b + a) by
  rw [sub_smul, one_smul, ← h, sub_sub_sub_cancel_right, ← add_assoc, sub_add_cancel], h, w3a_f,
   w3a_j, k hb, add_zero, w3a_a, ← mul_assoc] at p
 exact (mul_eq_zero.1 ((mul_eq_zero.1 p).resolve_right (inner_self_ne_zero.2 d))).elim (fun e => hac
  (sub_eq_zero.1 (by rwa [e, zero_smul] at h)).symm) fun e => hbc.symm (by
  rw [eq_add_of_sub_eq h, sub_eq_zero.1 e, one_smul, sub_add_cancel])
private lemma maxVolumeInscribed_simplicial {n : ℕ} (hn : 4 ≤ n) {S : Finset (EuclideanSpace ℝ (Fin
 3))} (hS : IsMaxVolumeInscribed n S) : 0 < polyVolume S ∧ ∀ p ∈ facetsOf S, (S.filter fun x =>
 inner ℝ x p.1 = p.2).card = 3 :=
 open Finset Real in
 have C := (exists_maxVolumeInscribed n hn).elim fun _ h => h.2.trans_le (hS.2 _ h.1.1)
 ⟨C, fun P i => by
 obtain ⟨M, Y, a, E, b, I, c, k, B, j, X, K⟩ := w3a_k i; have N := (w3a_3 K).2.2.2
 refine le_antisymm (not_lt.1 fun g => ?_) (N.ge.trans (card_le_card (insert_subset (w3a_e E B)
  (insert_subset (w3a_e I j) (singleton_subset_iff.2 (w3a_e k X))))))
 obtain ⟨v, G⟩ := exists_mem_notMem_of_card_lt_card (N.trans_lt g)
 obtain ⟨H, i⟩ := w3a_c G.1; let A := S.erase v
 obtain ⟨d, N⟩ : ∃ d ∈ S, inner ℝ d P.1 < P.2 := by_contra fun q => w3a_P (w3a_0 C) (w3a_r M)
  fun x m => (Y x m).antisymm (not_lt.1 (q ⟨x, m, ·⟩))
 obtain ⟨o, r, T⟩ := ball_subset_tetrahedron fun h : tripleProduct (b - a) (c - a) (d - a) = 0 =>
  K <| by
  have F := w3a_t M (j.trans B.symm) (X.trans B.symm); rw [← w3a_q, ← w3a_i, F, w3a_a, w3a_b, B]
   at h; rw [F, (mul_eq_zero.1 h).resolve_right (sub_neg.2 N.2).ne, zero_smul]
 have C {x} h (q : x = a ∨ x = b ∨ x = c) : x ∈ A := mem_erase.2 ⟨fun e => G.2 (by
  simp only [mem_insert, mem_singleton]; exact e ▸ q), h⟩
 have F := C E (.inl rfl); have O := C I (.inr (.inl rfl)); have U := C k (.inr (.inr rfl))
 have G := T.2.trans <| convexHull_mono (t := ↑A) <| by
  rintro _ (rfl | rfl | rfl | rfl); exacts [F, O, U, mem_erase.2 ⟨(N.2.ne <| · ▸ i), N.1⟩]
 have Q := mem_facetsOf_iff.2 ⟨M, (Y · <| mem_of_mem_erase ·), a, F, b, O, c, U, B, j, X, K⟩
 have C := hS.1.2 v H; let z := P.1 - P.2 • v
 have N : inner ℝ v z = 0 := (inner_sub_right ..).trans (sub_eq_zero.2 (i.trans ((w3a_a ..).trans
  ((w3a_g C).symm ▸ mul_one _)).symm))
 let u := ‖z‖ ^ 2
 have I := sq_pos_of_ne_zero <| norm_ne_zero_iff.2 fun e : z = 0 => (w3a_J (hS.1.2 a E) C
  (ne_of_mem_erase F)).ne' <| sub_eq_zero.2 <| by
  have r := sub_eq_zero.1 e; rw [r, w3a_a, ← i, r, w3a_a, w3a_g C, mul_one] at B; exact
   ((mul_right_eq_self₀.1 B).resolve_right (w3a_r M <| r ▸ · ▸ zero_smul ..)).symm
 have E : inner ℝ z P.1 = u := by
  dsimp only [u, z]
  rw [← real_inner_self_eq_norm_sq, inner_sub_right, w3a_a, w3a_d v, N, mul_zero, sub_zero]
 let V := (facetsOf A).filter fun p => p.2 < inner ℝ v p.1
 have K : P ∉ V := fun m => (w3a_c m).2.ne i.symm
 let f (p : _ × ℝ) x := facetArea A p * inner ℝ x p.1
 let g (p : _ × ℝ) x := facetArea A p * (inner ℝ x p.1 - p.2)
 let L := 0 ≤ ∑ p ∈ V, f p z; let s : ℝ := if L then 1 else -1; let J := if L then insert P V
  else V
 have U : s ^ 2 = 1 := by dsimp only [s]; split; exacts [one_pow 2, neg_one_sq]
 have W : 0 < s * ∑ p ∈ J, f p z := by
  dsimp only [J, s, f]; split
  · next h => rw [one_mul, sum_insert K, E]; exact add_pos_of_pos_of_nonneg (mul_pos (w3a_V Q) I) h
  · next h => rw [neg_one_mul, neg_pos]; exact not_le.1 h
 let D (t : ℝ) : ℝ := 1 + u * t ^ 2
 have j x : 0 < D x := add_pos_of_pos_of_nonneg one_pos (mul_nonneg I.le (sq_nonneg x))
 let q (t : ℝ) := (D t)⁻¹ • ((2 - D t) • v + (2 * s * t) • z)
 have F t (p : _ × ℝ) : inner ℝ (q t) p.1 - inner ℝ v p.1 = 2 * t / D t * (s * inner ℝ z p.1 - u *
  inner ℝ v p.1 * t) := by
  have h := (j t).ne'; rw [w3a_f, w3a_m, inv_mul_eq_div, div_sub' h, div_mul_eq_mul_div,
   div_eq_div_iff h h]; dsimp only [D]; ring1
 have l : Continuous D := continuous_const.add (continuous_const.mul (continuous_pow 2))
 have B : Continuous q := (l.inv₀ (j · |>.ne')).smul (((continuous_const.sub l).smul
  continuous_const).add ((continuous_const_mul _).smul continuous_const))
 have O : q 0 = v := by
  simp only [q, D, sq, mul_zero, add_zero, inv_one, zero_smul, one_smul]; norm_num1; apply one_smul
 have l (c : ℝ) {k} (h : 0 < k) := (continuous_const_mul c).continuousAt.eventually_lt
  continuousAt_const (mul_zero c ▸ h)
 obtain ⟨t, l⟩ := nonempty_of_mem (inter_mem (self_mem_nhdsWithin (s := .Ioi 0)) <|
  nhdsWithin_le_nhds <| (l (u * ∑ p ∈ J, f p v) W).and <| (l P.2 one_pos).and <|
  (A.finite_toSet.isClosed.isOpen_compl.mem_nhds (O.symm ▸ notMem_erase v S) |>
  B.continuousAt.eventually).and <| (eventually_all_finset V).2 fun p m =>
  continuousAt_const.eventually_lt (B.inner continuous_const).continuousAt (O.symm ▸ (w3a_c m).2))
 have B := div_pos (mul_pos zero_lt_two l.1) (j t)
 have O : ‖q t‖ = 1 := by
  rw [norm_smul, norm_inv, norm_of_nonneg (j t).le, inv_mul_eq_one₀ (j t).ne', ← sq_eq_sq₀ (j t).le
   (norm_nonneg _), eq_comm, norm_add_sq_real]; simp only [D, norm_smul, C, w3a_f, w3a_a, N,
   mul_pow, U, norm_eq_abs, sq_abs]; dsimp only [u]; ring1
 have j : J ⊆ (facetsOf A).filter fun p => p.2 < inner ℝ (q t) p.1 := fun p m => by
  let w {x} m := w3a_e (p := fun p => p.2 < inner ℝ (q t) p.1) (w3a_c m).1 (l.2.2.2.2 x m); dsimp
   only [J] at m; split at m
  · next h => exact (mem_insert.1 m).elim (· ▸ w3a_e Q (sub_pos.1 <| by
     rw [← i, F t P]; dsimp only [s]; rw [if_pos h, one_mul, E, mul_assoc, ← mul_one_sub, i]
     exact mul_pos B (mul_pos I (sub_pos.2 l.2.2.1)))) w
  · exact w m
 have E : ∑ p ∈ V, g p v < ∑ p ∈ J, g p (q t) := sub_pos.1 <| (mul_pos B (sub_pos.2
  l.2.1)).trans_eq <| by
  rw [show ∑ p ∈ V, g p v = ∑ p ∈ J, g p v by
   dsimp only [J]; split
   exacts [by dsimp only [g]; rw [sum_insert K, i, sub_self, mul_zero, zero_add], rfl], ←
    sum_sub_distrib, mul_sub, mul_sum, mul_right_comm u _ t, mul_sum, mul_sum, mul_sum,
    ← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by
   rw [← mul_sub (facetArea A p), sub_sub_sub_cancel_right, F t p, mul_left_comm]; ring1
 exact (hS.2 (insert (q t) A) ⟨by
  rw [card_insert_of_notMem l.2.2.2.1, card_erase_add_one H, hS.1.1], fun _ m => (mem_insert.1
   m).elim (· ▸ O) fun m => hS.1.2 _ (mem_of_mem_erase m)⟩).not_gt (by
  have i := polyVolume_insert_beyond_beneath T.1 G
  rw [← insert_erase H, i, i]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (E.trans_le <| sum_le_sum_of_subset_of_nonneg j
   fun _ m _ => let k := w3a_c m; mul_nonneg (w3a_V k.1).le (sub_nonneg.2 k.2.le)) w3a_D) _)⟩
private def IsPosFacet (S : Finset (EuclideanSpace ℝ (Fin 3))) (x y z : EuclideanSpace ℝ (Fin 3)) (p
 : EuclideanSpace ℝ (Fin 3) × ℝ) : Prop := p ∈ facetsOf S ∧ x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ inner ℝ x p.1 =
 p.2 ∧ inner ℝ y p.1 = p.2 ∧ inner ℝ z p.1 = p.2 ∧ 0 < tripleProduct (y - x) (z - x) p.1
private lemma isPosFacet_basic {S : Finset (EuclideanSpace ℝ (Fin 3))} (hsimp : ∀ p ∈ facetsOf S,
 (S.filter fun v => inner ℝ v p.1 = p.2).card = 3) {x y z : EuclideanSpace ℝ (Fin 3)} {p :
 EuclideanSpace ℝ (Fin 3) × ℝ} (hf : IsPosFacet S x y z p) : x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ IsPosFacet S y
 z x p ∧ IsPosFacet S z x y p ∧ (∀ v ∈ S, inner ℝ v p.1 = p.2 ↔ v = x ∨ v = y ∨ v = z) ∧ crossVec (y
 - x) (z - x) = ‖crossVec (y - x) (z - x)‖ • p.1 := open Finset in
 let ⟨j, l, o, n, c, i, d, k⟩ := hf; have q := (w3a_k j).1; let ⟨u, C, A, B⟩ := w3a_3 (w3a_R k.ne')
 have r := eq_of_subset_of_card_le (insert_subset (w3a_e l c) (insert_subset (w3a_e o i)
  (singleton_subset_iff.2 (w3a_e n d)))) ((hsimp _ j).trans B.symm).le
 ⟨u, C, A, ⟨j, o, n, l, i, d, c, (w3a_G x y z p.1).symm ▸ k⟩, ⟨j, n, l, o, d, c, i, ((w3a_G y z x
  p.1).trans (w3a_G x y z p.1)).symm ▸ k⟩, fun v m => ⟨fun e =>
  let s := r ▸ w3a_e (p := (inner ℝ · p.1 = p.2)) m e
  (mem_insert.1 s).imp_right fun s => (mem_insert.1 s).imp_right mem_singleton.1, fun h =>
   h.elim (· ▸ c) (·.elim (· ▸ i) (· ▸ d))⟩, by
  rw [w3a_t q (i.trans c.symm) (d.trans c.symm), norm_smul, q, mul_one, Real.norm_eq_abs, abs_of_pos
   k]⟩
private lemma simplicial_edge_iff_posFacet {S : Finset (EuclideanSpace ℝ (Fin 3))} {o :
 EuclideanSpace ℝ (Fin 3)} {r₀ : ℝ} (hr₀ : 0 < r₀) (hbo : Metric.ball o r₀ ⊆ convexHull ℝ (S : Set
 (EuclideanSpace ℝ (Fin 3)))) (hsph : ∀ x ∈ S, ‖x‖ = 1) (hsimp : ∀ p ∈ facetsOf S, (S.filter fun v
 => inner ℝ v p.1 = p.2).card = 3) : (∀ {x y z₁ z₂ p₁ p₂}, IsPosFacet S x y z₁ p₁ → IsPosFacet S x y
 z₂ p₂ → p₁ = p₂ ∧ z₁ = z₂) ∧ (∀ x ∈ S, ∀ y ∈ S, IsExposedEdge S x y ↔ ∃ z p, IsPosFacet S x y z p)
 ∧ (∀ p ∈ facetsOf S, ∃ x y z, IsPosFacet S x y z p) :=
 let _ := hsph; have B : w3a_B S := ⟨o, r₀, hr₀, hbo⟩
 have j a b u : tripleProduct (b - a) (a - a) u ≤ 0 ∧ tripleProduct (b - a) (b - a) u ≤ 0 := by
  simp only [← w3a_q, ← w3a_i, sub_self, w3a_z, w3a_p, le_refl, and_self]
 ⟨fun {x y z w p q} i d =>
  have A := isPosFacet_basic hsimp i; have E := isPosFacet_basic hsimp d
  have D {r a} (h : IsPosFacet S x y a r) := w3a_E A.1 (w3a_k h.1).1 (h.2.2.2.2.2.1.trans
   h.2.2.2.2.1.symm)
  have n {r s a b} (f : IsPosFacet S x y a r) (g : IsPosFacet S x y b s) := (onb_expand (D f)
   s.1).trans (by rw [(w3a_y (D g)).2.2.2.2.2, zero_smul, zero_add])
  have C {r s a b} (f : IsPosFacet S x y a r) (g : IsPosFacet S x y b s) : inner ℝ s.1 (crossVec r.1
   (‖y - x‖⁻¹ • (y - x))) ≤ 0 := nonpos_of_mul_nonpos_left (by
   have l := (w3a_b ..).trans_le (sub_nonpos.2 (g.2.2.2.2.1 ▸ w3a_o g.1 f.2.2.2.1))
   rwa [n f g, w3a_j, w3a_a, w3a_a, w3a_b a x r.1, f.2.2.2.2.2.2.1, f.2.2.2.2.1, sub_self, mul_zero,
    add_zero, w3a_U] at l)
   (mul_pos (inv_pos.2 (norm_sub_pos_iff.2 A.1.symm)) f.2.2.2.2.2.2.2)
  have D : q.1 = _ • p.1 := (n i d).trans <| by rw [(C i d).antisymm (neg_nonpos.1 (by
   have h := C d i; rwa [w3a_i, w3a_C q.1 p.1, ← w3a_i] at h)), zero_smul, zero_add]
  have C := w3a_Y B i.1 d.1 D (by have r := d.2.2.2.2.1.symm; rwa [D, w3a_a, i.2.2.2.2.1] at r)
  ⟨C, (((A.2.2.2.2.2.1 w d.2.2.2.1).1 (C ▸ d.2.2.2.2.2.2.1)).resolve_left E.2.2.1 |>.resolve_left
   E.2.1.symm).symm⟩,
 fun x n y i => ⟨fun h => have D := h.1; h.2.elim fun v ⟨_, h⟩ =>
  have A := h.1; have g := h.2.2
  have E : v ≠ 0 := fun e => (w3a_4 (sub_ne_zero.2 D.symm)).elim fun w k => w3a_P B k.1 fun a m =>
   if p : a = x then by rw [p] else if q : a = y then q ▸ sub_eq_zero.1 ((w3a_b ..).symm.trans k.2)
   else ((g a m p q).ne (by rw [← A, e, inner_zero_left, inner_zero_left])).elim
  let u := ‖v‖⁻¹ • v; have d a : inner ℝ a u = ‖v‖⁻¹ * inner ℝ v a := by rw [w3a_a, w3a_d]
  have F := (d y).trans ((congrArg _ (h.2.1.trans A.symm)).trans (d x).symm)
  have C {a} (m : a ∈ S) (p : a ≠ x) (q : a ≠ y) : inner ℝ a u < inner ℝ x u := by
   rw [d, d, A]; exact mul_lt_mul_of_pos_left (g a m p q) (inv_pos.2 (norm_pos_iff.2 E))
  (w3a_Z B n i (w3a_u E) D (fun a m => if p : a = x then by rw [p] else if q : a = y then by
   rw [q, F] else (C m p q).le) F fun a m e => if p : a = x then by rw [p]; exact (j ..).1
   else if q : a = y then by rw [q]; exact (j ..).2 else ((C m p q).ne e).elim).elim fun _ ⟨z, k⟩ =>
  ⟨z, _, k.1, n, i, k.2.1, rfl, k.2.2.1, k.2.2.2.1, k.2.2.2.2.2.1⟩,
 fun ⟨z, p, A⟩ => by
  have b := isPosFacet_basic hsimp A; obtain ⟨H, _, _, F, G, d, D, L⟩ := A; have C :=
   w3a_k H
  obtain ⟨q, w, A, J, E, I, N, K, _⟩ := w3a_Z B i n C.1 b.1.symm (fun v m => (C.2.1 v m).trans_eq
   d.symm) (G.trans d.symm) fun v m e => by
   rcases (b.2.2.2.2.2.1 v m).1 (e.trans d) with rfl | rfl | rfl
   exacts [(j ..).2, (j ..).1, by rw [w3a_C, w3a_G, neg_nonpos]; exact L.le]
  have H := (w3a_o A F).lt_of_ne fun e => by
   rcases ((isPosFacet_basic hsimp ⟨A, i, n, J, rfl, E, I, K⟩).2.2.2.2.2.1 z F).1 e with rfl | rfl |
    rfl; exacts [b.2.1 rfl, b.2.2.1 rfl, N.ne (D.trans d.symm)]
  have i a := (w3a_l p.1 q a).trans (congrArg₂ (· + ·) (w3a_d a p.1) (w3a_d a q))
  exact ⟨b.1, p.1 + q, p.2 + inner ℝ y q, by
   rw [i, G, E], by rw [i, d], fun v m I F => (i v).trans_lt <| (C.2.1 v m).lt_or_eq.elim (fun l =>
     add_lt_add_of_lt_of_le l (w3a_o A m)) fun e => ((b.2.2.2.2.2.1 v m).1 e).resolve_left I
     |>.resolve_left F ▸ D ▸ add_lt_add_right H _⟩⟩,
 fun p i => let ⟨J, _, a, E, b, A, c, C, d, n, j, G⟩ := w3a_k i;
 (lt_or_gt_of_ne fun e => G (by rw
  [w3a_t J (n.trans d.symm) (j.trans d.symm), e, zero_smul])).elim (⟨a, c, b, i, E, C, A, d, j, n,
  w3a_C .. ▸ neg_pos.2 ·⟩) (⟨a, b, c, i, E, A, C, d, n, j, ·⟩)⟩
section w3a_s
open Finset Metric Relation ReflTransGen Function RealInnerProductSpace
private def w3a_A S := (∀ x ∈ S, ‖x‖ = 1) ∧ ∀ {a b z p}, IsPosFacet S a b z p → IsExposedEdge S a b
private lemma w3a_c' {S v x y} (H : w3a_A S) (n : v ≠ 0) i k (o : x ≠ y)
 (A : ∀ z ∈ S, ⟪z, v⟫ ≤ ⟪x, v⟫) (j : ⟪y, v⟫ = ⟪x, v⟫) : (oneSkeleton S).Adj ⟨x, i⟩ ⟨y, k⟩ :=
 if d : ∀ z ∈ S, z ≠ x → z ≠ y → ⟪z, v⟫ < ⟪x, v⟫ then ⟨o, v, _, w3a_d .., (w3a_d ..).trans j, fun z
  m a b => (w3a_d ..).trans_lt (d z m a b)⟩
 else by
  obtain ⟨c, g, p, s, t⟩ : ∃ c ∈ S, c ≠ x ∧ c ≠ y ∧ ⟪c, v⟫ = ⟪x, v⟫ := by_contra fun h => d fun
   z m a b => (A z m).lt_of_ne (h ⟨z, m, a, b, ·⟩)
  set u := ‖v‖⁻¹ • v; have q := w3a_u n
  have d {z} (e : ⟪z, v⟫ = ⟪x, v⟫) : ⟪z, u⟫ = ⟪x, u⟫ := (w3a_a ..).trans (e ▸ (w3a_a ..).symm)
  have n := sphere_three_not_collinear (H.1 x i) (H.1 y k) (H.1 c g) o p.symm s.symm
  have r := mem_facetsOf_iff (p := (u, _)).2 ⟨q, (w3a_L <| A · ·), x, i, y, k, c, g, rfl, d j,
   d t, n⟩
  exact (lt_or_gt_of_ne fun e => n (by rw [w3a_t q (d j) (d t), e, zero_smul])).elim (fun l =>
   (oneSkeleton S).adj_symm (H.2 ⟨r, k, i, g, d j, rfl, d t, by
   rw [w3a_C, w3a_G]; exact neg_pos.2 l⟩)) (H.2 ⟨r, i, k, g, rfl, d j, d t, ·⟩)
private lemma w3a_1 {S v} (H : w3a_A S) (u z : S) (o : ⟪u.1, v⟫ < ⟪z.1, v⟫) : ∃ w,
 (oneSkeleton S).Adj u w ∧ ⟪u.1, v⟫ < ⟪w.1, v⟫ :=
 have i := H.1 _ u.2; have d {x} m n := w3a_J (H.1 x m) i n
 have k : z.1 ∈ S.erase u.1 := mem_erase.2 ⟨fun e => o.ne (e ▸ rfl), z.2⟩
 let f x := ⟪x - u.1, v⟫ / (1 - ⟪x, u.1⟫)
 ((S.erase u.1).exists_max_image f ⟨z.1, k⟩).elim fun w j =>
 have e := mem_erase.1 j.1; let c := f w
 have l : 0 < c := (div_pos ((w3a_b ..).trans_gt (sub_pos.2 o)) (d z.2 (ne_of_mem_erase
  k))).trans_le (j.2 z.1 k)
 if h : v + c • u.1 = 0 then ((S.erase u.1).exists_max_image (⟪·, u.1⟫) ⟨w, j.1⟩).elim fun y k =>
  have g := mem_erase.1 k.1
  ⟨⟨y, g.2⟩, ⟨g.1.symm, u.1 + y, ⟪y, u.1⟫ + 1, by rw [w3a_l, w3a_g i, w3a_d, add_comm],
   by rw [w3a_l, w3a_g (H.1 y g.2), w3a_d], fun x m q r => by
    rw [w3a_l, w3a_d x, w3a_d x]; exact add_lt_add_of_le_of_lt (k.2 x (mem_erase.2 ⟨q, m⟩))
     (sub_pos.1 (w3a_J (H.1 x m) (H.1 y g.2) r))⟩, by
   rw [eq_neg_of_add_eq_zero_left h, w3a_n, w3a_n, neg_lt_neg_iff, w3a_a, w3a_a, w3a_g i]; exact
    mul_lt_mul_of_pos_left (sub_pos.1 (d g.2 g.1)) l⟩
 else
  have k x : ⟪x, v + c • u.1⟫ - ⟪u.1, v + c • u.1⟫ = ⟪x - u.1, v⟫ - c * (1 - ⟪x, u.1⟫) := by
   rw [← w3a_b, w3a_j, w3a_a, w3a_b, w3a_b, w3a_g i]; ring1
  ⟨⟨w, e.2⟩, w3a_c' H h u.2 e.2 e.1.symm (fun x m => if e : x = u.1 then e ▸ le_rfl else
   sub_nonpos.1 ((k x).trans_le (sub_nonpos.2 ((div_le_iff₀ (d m e)).1 (j.2 x (mem_erase.2 ⟨e,
   m⟩)))))) (sub_eq_zero.1 ((k w).trans (sub_eq_zero.2 (div_mul_cancel₀ _ (d e.2 e.1).ne').symm))),
   sub_pos.1 ((w3a_b ..).symm.trans_gt ((div_pos_iff_of_pos_right (d e.2 e.1)).1 l))⟩
private lemma w3a_e' {S} (q : 4 ≤ S.card) (H : w3a_A S) (B : w3a_B S) :
 IsThreeConnected (oneSkeleton S) :=
 let G := oneSkeleton S
 let c (R : Finset S) a b := G.Adj a b ∧ a ∉ R ∧ b ∉ R
 have E {R a b} (h : ReflTransGen (c R) a b) : ReflTransGen (c R) b a := head_induction_on h refl
  fun h _ i => i.trans (single ⟨h.1.symm, h.2.2, h.2.1⟩)
 have F {R : Finset S} {q t} (P : q ≠ 0) (o : ∀ r ∈ R, ⟪r.1, q⟫ ≤ t) {u v : S} (j : t < ⟪u.1, q⟫)
  (n : t < ⟪v.1, q⟫) : ReflTransGen (c R) u v :=
  have K {x : S} (l : t < ⟪x.1, q⟫) : ∃ m : S, (∀ y : S, ⟪y.1, q⟫ ≤ _) ∧ _ ∧ _ :=
   let O := @filter S (ReflTransGen (c R) x) (Classical.decPred _) univ
   let f {y} h : y ∈ O := w3a_h.2 ⟨mem_univ y, h⟩
   (exists_max_image O (⟪·.1, q⟫) ⟨x, f refl⟩).elim fun m J =>
   have I := l.trans_le (J.2 x (f refl)); have A := (w3a_h.1 J.1).2
   ⟨m, fun y => not_lt.1 fun l => (w3a_1 H m y l).elim fun w k => k.2.not_ge (J.2 w (f (A.tail ⟨k.1,
    (I.not_ge <| o _ ·), ((I.trans k.2).not_ge <| o _ ·)⟩))), I, A⟩
  (K j).elim fun a D => (K n).elim fun b C =>
  D.2.2.trans (if e : a = b then e ▸ E C.2.2 else (E C.2.2).head ⟨w3a_c' H P a.2 b.2 (e <|
   Subtype.ext ·) (D.1 ⟨·, ·⟩) ((D.1 b).antisymm (C.1 a)), (D.2.1.not_ge <| o _ ·), (C.2.1.not_ge <|
   o _ ·)⟩)
 ⟨(Fintype.card_coe S).symm ▸ q, fun R o u v j n =>
 if C : R.card ≤ 1 then
  if h : R.Nonempty then h.elim fun r A => have o := H.1 r r.2
   have k {x : S} (m : x ∉ R) : -1 < ⟪x.1, -r.1⟫ := (w3a_n x.1 r.1).symm ▸
    neg_lt_neg (sphere_inner_lt_one (H.1 _ x.2) o (m <| Subtype.ext · ▸ A)).2
   F (neg_ne_zero.2 (w3a_r o)) (fun x m => by rw [card_le_one_iff.1 C m A, w3a_n, w3a_g o]) (k j)
    (k n)
  else
   have k (x : S) := (neg_lt_neg one_lt_two).trans_le (neg_le_of_abs_le
    ((abs_real_inner_le_norm x.1 u.1).trans_eq (by rw [H.1 _ x.2, H.1 _ u.2, mul_one])))
   F (w3a_r (H.1 _ u.2)) (fun _ m => (h ⟨_, m⟩).elim) (k u) (k v)
 else by
 obtain ⟨x, y, e, rfl⟩ := card_eq_two.1 (o.antisymm (not_le.1 C))
 let f a q := ⟪a - x.1, q⟫; let d := y.1 - x.1
 have A {z : S} (m : z ∉ ({x, y} : Finset S)) := sphere_three_not_collinear (H.1 _ x.2) (H.1 _ y.2)
  (H.1 _ z.2) (e <| Subtype.ext ·) (m <| Subtype.ext ·.symm ▸ mem_insert_self ..) (m <|
  Subtype.ext ·.symm ▸ mem_insert_of_mem (mem_singleton.2 rfl))
 have o {a b : S} (h : f b.1 (crossVec d (a.1 - x.1)) ≠ 0) : ReflTransGen (c _) a b :=
  let w := crossVec d (a.1 - x.1); let p := crossVec w d
  have c : 0 < f a.1 p := (real_inner_self_pos.2 fun e => h (by dsimp only [f]; rw [e,
   w3a_p])).trans_eq ((w3a_i ..).trans ((w3a_q ..).trans (w3a_i ..).symm)).symm
  let q := ((1 - f b.1 p) / f b.1 w) • w + p
  have C : f a.1 q = f a.1 p := by
   dsimp only [f]; rw [w3a_j, w3a_a, (crossVec_props d _ 0).2.1, mul_zero, zero_add]
  F (fun e : q = 0 => c.ne' (C ▸ e.symm ▸ w3a_p _)) (fun r m => (mem_insert.1 m).elim (· ▸
   le_rfl) fun m => sub_nonpos.1 <| by
   rw [mem_singleton.1 m, ← w3a_b, w3a_j, w3a_a, (crossVec_props d _ 0).1, (crossVec_props w d
    0).2.1, mul_zero, add_zero])
   (sub_pos.1 ((w3a_b ..).symm.trans_gt (C.symm ▸ c)))
   (sub_pos.1 (by rw [← w3a_b, w3a_j, w3a_a, div_mul_cancel₀ _ h, sub_add_cancel]; exact one_pos))
 let w := crossVec d (u.1 - x.1)
 exact if C : f v.1 w ≠ 0 then o C else
 (by_contra fun a => w3a_P B (A j) fun r m => sub_eq_zero.1 ((w3a_b ..).symm.trans (by_contra (a
  ⟨⟨r, m⟩, ·⟩))) : ∃ z : S, f z.1 w ≠ 0).elim fun z D =>
 have c := w3a_X (A j) (crossVec_props d _ 0).1 (not_not.1 C)
 (o D).trans <| E <| o fun e => A n <| by
  dsimp only [f] at e; rw [c, w3a_a] at e; rw [c, (mul_eq_zero.1 e).resolve_right D, zero_smul]⟩
private def w3a_S S := ∀ p ∈ facetsOf S, (S.filter (⟪·, p.1⟫ = p.2)).card = 3
private lemma w3a_d' {S x y z b w p} (M : w3a_S S) (f : IsPosFacet S x y z p)
 (g : IsPosFacet S x b w p) : b = y :=
 have d := (isPosFacet_basic M f).2.2.2.2.2.1; have c := isPosFacet_basic M g
 ((d _ g.2.2.1).1 g.2.2.2.2.2.1 |>.resolve_left c.1.symm).resolve_right fun r =>
  f.2.2.2.2.2.2.2.not_gt <| neg_pos.1 <| w3a_C .. ▸ r ▸ (((d _ g.2.2.2.1).1
  g.2.2.2.2.2.2.1).resolve_left c.2.2.1 |>.resolve_right (r ▸ c.2.1.symm)) ▸ g.2.2.2.2.2.2.2
private def w3a_g' S v x (p : _ × ℝ) := p ∈ facetsOf S ∧ ⟪x, p.1⟫ = p.2 ∧
 (∃ y ∈ S, ⟪y, p.1⟫ = p.2 ∧ ⟪y, v⟫ < ⟪x, v⟫) ∧ ∃ z ∈ S, ⟪z, p.1⟫ = p.2 ∧ ⟪x, v⟫ < ⟪z, v⟫
private lemma w3a_t' {S v x} (B : w3a_B S) (H : ∀ z ∈ S, ‖z‖ = 1) (D : v ≠ 0) (o : x ∈ S)
 (a b c : {p // w3a_g' S v x p}) (G : a.1 ≠ b.1) (M : a.1 ≠ c.1) (R : b.1 ≠ c.1) : False :=
 let d z := ⟪z, v⟫
 have W (a : {p // w3a_g' S v x p}) : ∃ u, d u = 0 ∧ ⟪u, a.1.1⟫ = 0 ∧ ∀ b : {p // w3a_g' S v x p},
  b.1 ≠ a.1 → ⟪u, b.1.1⟫ < 0 := a.2.2.2.1.elim fun y D => a.2.2.2.2.elim fun z C =>
  have V := a.2.2.1; have U := sub_pos.2 C.2.2; have Q := sub_pos.2 D.2.2
  let w := (d z - d x) • (y - x) + (d x - d y) • (z - x)
  have I g : ⟪w, g⟫ = _ := by rw [w3a_m, w3a_b, w3a_b]
  ⟨w, (I v).trans (by rw [← neg_sub (d y), neg_mul, mul_comm, add_neg_cancel]), (I _).trans (by
   rw [D.2.1, C.2.1, V, sub_self, mul_zero, zero_add, mul_zero]), fun b Z =>
   have N := b.2.2.1; have J := w3a_F U.le (sub_nonpos.2 ((w3a_o b.2.1 D.1).trans_eq N.symm))
   have O := w3a_F Q.le (sub_nonpos.2 ((w3a_o b.2.1 C.1).trans_eq N.symm))
   have f {r t} (h : t * (⟪r, b.1.1⟫ - _) = 0) n :=
    (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left n)).trans N
   (I _).trans_lt <| (add_nonpos J O).lt_of_ne fun e => Z (w3a_9 B
    (let k {a b} (l : d a < d b) : a ≠ b := (l.ne <| · ▸ rfl)
     sphere_three_not_collinear (H x o) (H y D.1) (H z C.1) (k D.2.2).symm (k C.2.2)
      (k (D.2.2.trans C.2.2))) a.2.1 b.2.1 V D.2.1 C.2.1 N
    (f (J.antisymm (e ▸ add_le_of_nonpos_right O)) U.ne')
    (f (O.antisymm (e ▸ add_le_of_nonpos_left J)) Q.ne')).symm⟩
 (Classical.axiomOfChoice W).elim fun u C =>
 let T a b := tripleProduct (u a) (u b) v
 have N {a b c} (i : a.1 ≠ b.1) (o : c.1 ≠ b.1) (f : 0 ≤ T a b) (g : 0 ≤ T b c) : False :=
  have V := (C a).2.2 b i.symm
  have J := f.lt_of_ne' fun z => ((C b).2.2 a i).ne <| by
   rw [w3a_Q (u := u a) (v := u b) (fun e => V.ne (by rw [e, inner_zero_left])) (by
    dsimp only [T] at z; rw [w3a_X D (C a).1 (C b).1, z, zero_div, zero_smul]),
    w3a_f, (C a).2.1, mul_zero]
  (add_neg_of_nonpos_of_neg (w3a_F g V.le) (mul_neg_of_pos_of_neg J ((C c).2.2 b o.symm))).ne <| by
   have l : ⟪crossVec (crossVec (u b) v) (crossVec (u a) (u c)), b.1.1⟫ = 0 := by
    rw [w3a_X D (C a).1 (C c).1, (crossVec_props _ _ 0).2.2.2.2.1, w3a_M, w3a_f _ v (u b),
     (w3a_d (u b) v).trans (C b).1, mul_zero, zero_smul, sub_zero, inner_neg_left, w3a_f,
     (C b).2.1, mul_zero, neg_zero]
   rw [w3a_M, w3a_b, w3a_f, w3a_f, w3a_d (u c), w3a_d (u a), w3a_i, w3a_i, w3a_C (u b), neg_mul,
    sub_eq_add_neg, ← neg_add, neg_eq_zero] at l; exact l
 let E {a b} (h : T a b ≤ 0) : 0 ≤ T b a := (neg_nonneg.2 h).trans_eq (w3a_C ..).symm
 have O {x y} u w v h := (le_total 0 (T y c)).elim (N u w h) fun g => (le_total 0 (T c x)).elim
  (N v u.symm · h) fun k => N v.symm w.symm (E k) (E g)
 (le_total 0 (T a b)).elim (O G R.symm M.symm) (O G.symm M.symm R.symm ∘ E)
private lemma w3a_f' {S} (q : 4 ≤ S.card) (B : w3a_B S) (H : w3a_A S) (M : w3a_S S) (P : ∀ u p q,
 (oneSkeleton S).Adj u p → (oneSkeleton S).Adj u q → ReflTransGen (fun a b : S => ∃ p, IsPosFacet S
 u.1 a.1 b.1 p) p q) : (facetsOf S).card = 2 * S.card - 4 := by
 let F := facetsOf S; let g (e : S × S) := e.1.1 - e.2.1
 obtain ⟨s, A⟩ := (Set.finite_range fun e => -g e 0 / g e 1).exists_notMem
 obtain ⟨t, o⟩ := (Set.finite_range fun e => -(g e 0 + g e 1 * s) / g e 2).exists_notMem
 let v := WithLp.toLp 2 ![1, s, t]; let d x := ⟪x, v⟫
 have E {x y} (i : x ∈ S) (D : y ∈ S) (l : x ≠ y) : d x ≠ d y := fun e =>
  let k : S × S := (⟨x, i⟩, ⟨y, D⟩)
  have z : g k 0 * 1 + g k 1 * s + g k 2 * t = 0 := (inner3_eq ..).symm.trans ((w3a_b ..).trans
   (sub_eq_zero.2 e))
  have c : g k 2 = 0 := by_contra fun h => o ⟨k, (div_eq_iff h).2 (neg_eq_iff_add_eq_zero.2 (by
   rwa [mul_one, mul_comm (g k 2)] at z))⟩
  have b : g k 1 = 0 := by_contra fun h => A ⟨k, (div_eq_iff h).2 (neg_eq_iff_add_eq_zero.2 (by
   rwa [c, zero_mul, add_zero, mul_one, mul_comm (g k 1)] at z))⟩
  l <| sub_eq_zero.1 <| w3a_v (by
   rwa [b, c, mul_one, zero_mul, zero_mul, add_zero, add_zero] at z) b c
 let A := w3a_g' S v
 have Y {K} (U : K ⊆ S) (l : 1 < K.card) : ∃ a ∈ K, ∃ c ∈ K.erase a, (∀ x ∈ K, d a ≤ d x) ∧ ∀ x ∈
  K, d x ≤ d c :=
  have G := card_pos.1 (one_pos.trans l)
  (K.exists_min_image d G).elim fun a o => (K.exists_max_image d G).elim fun c C =>
  ⟨a, o.1, c, mem_erase.2 ⟨fun e => (exists_mem_ne l a).elim fun z h => E (U h.1) (U o.1) h.2
   ((e ▸ C.2 z h.1).antisymm (o.2 z h.1)), C.1⟩, o.2, C.2⟩
 let L {α} p := @filter α p (Classical.decPred _)
 have Z p (m : p ∈ F) : (L (A · p) S).card = 1 :=
  have G := M p m
  (Y (filter_subset ..) (by omega)).elim fun a ⟨o, c, C⟩ =>
  (card_eq_one.1 (by rw [card_erase_of_mem C.1, card_erase_of_mem o, G])).elim fun b O =>
  have Q := mem_erase.1 (O.symm.subset (mem_singleton_self b)); have I := mem_erase.1 Q.2
  have N := w3a_c o; have G := w3a_c I.2; have J := w3a_c (mem_of_mem_erase C.1)
  card_eq_one.2 ⟨b, eq_singleton_iff_unique_mem.2 ⟨w3a_h.2 ⟨G.1, m, G.2, ⟨a, N.1, N.2, (C.2.1 b
   I.2).lt_of_ne (E N.1 G.1 I.1.symm)⟩, ⟨c, J.1, J.2, (C.2.2 b I.2).lt_of_ne (E G.1 J.1 Q.1)⟩⟩, fun
   q m => have h := w3a_h.1 m; h.2.2.2.1.elim fun y r => h.2.2.2.2.elim fun z k =>
   mem_singleton.1 (O ▸ mem_erase.2 ⟨(· ▸ k.2.2 |>.not_ge (C.2.2 z (w3a_e k.1 k.2.1))), mem_erase.2
    ⟨(· ▸ r.2.2 |>.not_ge (C.2.1 y (w3a_e r.1 r.2.1))), w3a_e h.1 h.2.2.1⟩⟩)⟩⟩
 obtain ⟨I, J, C, U, W, V⟩ := Y Subset.rfl (by omega)
 have N := mem_of_mem_erase U
 have O x (j : x ∈ (S.erase I).erase C) : (L (A x) F).card = 2 := by
  have k := mem_of_mem_erase j; have o := mem_of_mem_erase k
  have c {a b} (P : S → Prop) [DecidablePred P] (h : ReflTransGen _ a b) : P a → ¬P b → ∃ u w p,
   IsPosFacet S x u.1 w.1 p ∧ P u ∧ ¬P w := head_induction_on h (fun p n => (n p).elim) fun {y z} h
   _ i a b => Exists.elim h fun p f => if k : P z then i k b else ⟨y, z, p, f, a, k⟩
  have D {a b} : ⟪a, -v⟫ < ⟪b, -v⟫ ↔ d b < d a := by rw [w3a_n, w3a_n, neg_lt_neg_iff]
  obtain ⟨f, O⟩ := w3a_1 H ⟨x, o⟩ ⟨C, N⟩ ((V x o).lt_of_ne (E o N (ne_of_mem_erase j)))
  obtain ⟨g, Q⟩ := w3a_1 (v := -v) H ⟨x, o⟩ ⟨I, J⟩
   (D.2 ((W x o).lt_of_ne (E J o (ne_of_mem_erase k).symm))); have Z := D.1 Q.2
  obtain ⟨a, b, z, C, i, u⟩ := c (d x < d ·.1) (P _ f g O.1 Q.1) O.2 Z.not_gt
  obtain ⟨c, w, Y, D, l, k⟩ := c (d ·.1 < d x) (P _ g f Q.1 O.1) Z O.2.not_gt
  let p : {r // A x r} := ⟨z, C.1, C.2.2.2.2.1, ⟨_, b.2, C.2.2.2.2.2.2.1, (not_lt.1
   u).lt_of_ne (E b.2 o (isPosFacet_basic M C).2.2.1)⟩, _, a.2, C.2.2.2.2.2.1, i⟩
  let q : {r // A x r} := ⟨Y, D.1, D.2.2.2.2.1, ⟨_, c.2, D.2.2.2.2.2.1, l⟩, _, w.2,
   D.2.2.2.2.2.2.1, (not_lt.1 k).lt_of_ne (E o w.2 (isPosFacet_basic M D).2.2.1.symm)⟩
  have G : p.1 ≠ q.1 := fun e : z = Y => (i.trans (w3a_d' M C (e ▸ D) ▸ l)).false
  exact (congrArg card <| ext fun r => ⟨fun m => by_contra fun n =>
   w3a_t' B H.1 (one_ne_zero <| congrArg (· 0) ·) o p q ⟨r, (w3a_h.1 m).2⟩ G
   (n <| mem_insert.2 <| .inl ·.symm) (n <| mem_insert.2 <| .inr <| mem_singleton.2 ·.symm),
   fun m => by rcases mem_insert.1 m with rfl | m; exacts [w3a_h.2 ⟨C.1, p.2⟩,
    mem_singleton.1 m ▸ w3a_h.2 ⟨D.1, q.2⟩]⟩).trans (card_pair G)
 have R {x} (h : ∀ p, ¬A x p) := card_eq_zero.2 (eq_empty_of_forall_notMem (s := L (A x) F) fun _
  m => h _ (w3a_h.1 m).2)
 rw [show F.card = ∑ x ∈ S, (L (A x) F).card by
   let c {α} p := @card_filter α p (Classical.decPred p); rw [sum_congr rfl fun _ _ => c _ F,
    sum_comm, sum_congr rfl fun p m => (c _ S).symm.trans (Z p m), sum_const, smul_eq_mul, mul_one],
    ← add_sum_erase S _ J, ← add_sum_erase _ _ U, R fun _ h => h.2.2.1.elim fun y k => (W y
    k.1).not_gt k.2.2, R fun _ h => h.2.2.2.elim fun y k => (V y k.1).not_gt k.2.2, sum_congr rfl O,
    sum_const, card_erase_of_mem U, card_erase_of_mem J, smul_eq_mul]; omega
private lemma w3a_r' {S u a m i p v l o} (B : w3a_B S) (h : w3a_S S) (H : ∀ x ∈ S, ‖x‖ = 1)
 (g : p ∈ S) (r : p ≠ u) (I : IsPosFacet S u m i l) (L : IsPosFacet S u a m o)
 (Z : ⟪p - u, v⟫ = 0) : let f x := ⟪x - u, v⟫ / (1 - ⟪x, u⟫); f i ≤ f m → f a ≤ f m → 0 ≤ f m :=
 fun K O =>
 let d x y := ⟪x - u, y⟫; let P := d m v / (1 - ⟪m, u⟫)
 have T := isPosFacet_basic h I; have k := isPosFacet_basic h L
 have q := H u I.2.1; have V {x} r n := w3a_J (H x r) q n
 have Y {r x y w} (f : IsPosFacet S u x y r) j s c e : d w r.1 < 0 := (w3a_b ..).trans_lt <|
  sub_neg.2 <| f.2.2.2.2.1.symm ▸ (w3a_o f.1 j).lt_of_ne fun z =>
   (((isPosFacet_basic h f).2.2.2.2.2.1 w j).1 z).elim s (·.elim c e)
 have D := I.2.2.2.2; have A := L.2.2.2.2; have c := D.2.2.2; have n := L.2.2.1
 have b : a ≠ i := fun e => c.not_ge <| neg_nonneg.1 <| by
  have J := A.2.2.2; rw [← w3a_9 B (w3a_R c.ne') I.1 L.1 D.1 D.2.1 D.2.2.1 A.1 A.2.2.1
   ((congrArg (⟪·, o.1⟫) e.symm).trans A.2.1), e, w3a_C] at J; exact J.le
 have j := Y I n k.1.symm k.2.1 b; have f := Y L I.2.2.2.1 T.2.2.1 b.symm T.2.1.symm
 let J := v + P • u
 have t x : d x J = d x v - P * (1 - ⟪x, u⟫) := by
  dsimp only [d, J]; rw [w3a_j, w3a_a, w3a_b _ _ u, w3a_g q, ← neg_sub (1 : ℝ) ⟪x, u⟫, mul_neg,
   ← sub_eq_add_neg]
 have Y {x r} (e : ⟪x, r⟫ = ⟪u, r⟫) : d x r = 0 := (w3a_b ..).trans (sub_eq_zero.2 e)
 let M := d a J / d a l.1; let N := d i J / d i o.1; let Q := J - M • l.1 - N • o.1
 have s w : d w Q = d w J - M * d w l.1 - N * d w o.1 := by
  dsimp only [d, Q]; rw [inner_sub_right, inner_sub_right, w3a_a, w3a_a]
 have x : d m Q = 0 := by
  rw [s, t, Y (D.2.1.trans D.1.symm), Y (A.2.2.1.trans A.1.symm), div_mul_cancel₀ _
   (V I.2.2.1 T.1.symm).ne', mul_zero, mul_zero, sub_self, sub_zero, sub_zero]
 have y : d i Q = 0 := by
  rw [s, Y (D.2.2.1.trans D.1.symm), mul_zero, sub_zero, div_mul_cancel₀ _ f.ne, sub_self]
 have z : Q = 0 := by_contra fun e => mul_ne_zero (norm_ne_zero_iff.2 (w3a_R c.ne')) j.ne <| by
  have w := (w3a_a ..).symm.trans <|
   (congrArg (d a) (T.2.2.2.2.2.2.symm.trans (w3a_X e x y))).trans (w3a_a ..)
  change _ = _ * d a Q at w; rwa [s, div_mul_cancel₀ _ j.ne, Y (A.2.1.trans A.1.symm), sub_self,
   mul_zero, sub_zero, mul_zero] at w
 have R {x} {r : _ × ℝ} c h e (w : d x r.1 < 0) q (y : ⟪u, r.1⟫ = r.2) :=
  w3a_F (div_nonneg_of_nonpos ((t x).trans_le (sub_nonpos.2 ((div_le_iff₀ (V c h)).1 e))) w.le)
   ((w3a_b ..).trans_le (sub_nonpos.2 ((w3a_o (p := r) q g).trans_eq y.symm)))
 nonneg_of_mul_nonneg_left (neg_nonpos.1 <| (by
  rw [t]; dsimp only [d]; rw [Z, zero_sub] : _ = d p J).trans_le <|
  (sub_eq_zero.1 (sub_sub (d p J) _ _ ▸ (s p).symm.trans (z.symm ▸ w3a_p _))).trans_le
  (add_nonpos (R n k.1.symm O j I.1 D.1) (R I.2.2.2.1 T.2.2.1 K f L.1 A.1))) (V g r)
end w3a_s
private lemma simplicial_planarTriangulation {n : ℕ} (hn : 4 ≤ n) {S : Finset (EuclideanSpace ℝ (Fin
 3))} (hcard : S.card = n) (hsph : ∀ x ∈ S, ‖x‖ = 1) {o : EuclideanSpace ℝ (Fin 3)} {r₀ : ℝ} (hr₀ :
 0 < r₀) (hbo : Metric.ball o r₀ ⊆ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3)))) (hsimp : ∀ p ∈
 facetsOf S, (S.filter fun v => inner ℝ v p.1 = p.2).card = 3) : IsThreeConnectedPlanarTriangulation
 (oneSkeleton S) ∧ (facetsOf S).card = 2 * n - 4 ∧ (∀ u v₁ v₂ : S, (oneSkeleton S).Adj u v₁ →
 (oneSkeleton S).Adj u v₂ → Relation.ReflTransGen (fun a b : S => ∃ p, IsPosFacet S u.1 a.1 b.1 p)
 v₁ v₂) :=
 open Finset Relation ReflTransGen Function in
 let F := facetsOf S; let G := oneSkeleton S; let B : w3a_B S := ⟨o, r₀, hr₀, hbo⟩
 have q := hcard ▸ hn; have K := simplicial_edge_iff_posFacet hr₀ hbo hsph hsimp
 have Q {x y z p} (f : IsPosFacet S x y z p) := isPosFacet_basic hsimp f
 have E {a b z p} (f : IsPosFacet S a b z p) := (K.2.1 a f.2.1 b f.2.2.1).2 ⟨z, p, f⟩
 have H : w3a_A S := ⟨hsph, E⟩
 by
 obtain ⟨A, D⟩ := Classical.axiomOfChoice fun g : {q : S × S // G.Adj q.1 q.2} =>
  ((K.2.1 _ g.1.1.2 _ g.1.2.2).1 g.2).elim fun z ⟨p, f⟩ =>
   (⟨(⟨z, f.2.2.2.1⟩, p), f⟩ : ∃ r : S × _, IsPosFacet S _ _ r.1.1 r.2)
 let U u v h := (A ⟨(u, v), h⟩).1; let N u v h := (A ⟨(u, v), h⟩).2; have C u v h := D ⟨(u, v), h⟩
 have W {u v w} {p} (g : IsPosFacet S u.1 v.1 w.1 p) : U u v (E g) = w := Subtype.ext (K.1 (C u
  v (E g)) g).2
 have X u v h := let b := Q (C u v h); (⟨E b.2.2.2.1, E b.2.2.2.2.1, W b.2.2.2.1, W b.2.2.2.2.1⟩ :
  ∃ p : G.Adj v _, ∃ q : G.Adj _ u, U v _ p = u ∧ U _ u q = v)
 let D (u a b : S) := ∃ p, IsPosFacet S u.1 a.1 b.1 p
 let A u (x : {v // G.Adj u v}) : {v // G.Adj u v} := ⟨_, (X u x.1 x.2).2.1.symm⟩
 have L u : Injective (A u) := LeftInverse.injective (g := fun y => ⟨_, (X y.1 u y.2.symm).1⟩)
  fun z => Subtype.ext (X u z.1 z.2).2.2.2
 have J u k : ∀ x, ReflTransGen (D u) x.1 ((A u)^[k] x).1 := Nat.rec (fun _ => refl) (fun _ i x =>
  (single ⟨_, C u x.1 x.2⟩).trans (i _)) k
 have y {u a b} (h : ReflTransGen (D u) a b) : ReflTransGen (D u) b a := head_induction_on h refl
   fun {d c} k _ r => r.trans <| k.elim fun _ g =>
  let x : {v // G.Adj u v} := ⟨d, E g⟩
  have I {i j} (l : i < j) (e : (A u)^[i] x = (A u)^[j] x) : ReflTransGen (D u) c d := by
   have r := J u (j - i).pred (A u x)
   rwa [← iterate_succ_apply, Nat.succ_pred_eq_of_pos (by omega), ((L
    u).iterate i (by rwa [← iterate_add_apply, add_tsub_cancel_of_le l.le, eq_comm]) : (A u)^[_] x =
    x), show (A u x).1 = c from W g] at r
  (Finite.exists_ne_map_eq_of_infinite ((A u)^[·] x)).elim fun _ ⟨_, h⟩ =>
   h.1.lt_or_gt.elim (I · h.2) (I · h.2.symm)
 have z u p q (H : G.Adj u p) (g : G.Adj u q) : ReflTransGen (D u) p q := by
  obtain ⟨v, _, Z⟩ := H.2
  let I := @Subtype.fintype _ (G.Adj u) (Classical.decPred _) _
  let O := @filter _ (ReflTransGen (D u) q ·.1) (Classical.decPred _) (@univ _ I)
  have J {x} h : x ∈ O := w3a_h.2 ⟨@mem_univ _ I x, h⟩
  let d x y := inner ℝ (x - u.1) y; let W x := d x v / (1 - inner ℝ x u.1)
  obtain ⟨m, D⟩ := exists_max_image O (W ·.1.1) ⟨⟨q, g⟩, J refl⟩; have r := (w3a_h.1 D.1).2
  obtain ⟨a, T⟩ := Finite.surjective_of_injective (L u) m
  have I := C u m.1 m.2; let P := W m.1.1
  have L : IsPosFacet S u.1 a.1.1 m.1.1 (N u a.1 a.2) := congrArg (·.1.1) T ▸ C u a.1 a.2
  have g : 0 ≤ P := w3a_r' B hsimp hsph p.2 H.1.symm I L
   ((w3a_b ..).trans (sub_eq_zero.2 ((w3a_d ..).trans (Z.2.1.trans (Z.1.symm.trans (w3a_d ..))))))
   (D.2 (A u m) (J (r.tail ⟨_, I⟩))) (D.2 a (J (r.trans (y (single ⟨_, L⟩)))))
  exact y <| (show m.1 = p from by_contra fun k => g.not_gt <| div_neg_of_neg_of_pos ((w3a_b
   ..).trans_lt (sub_neg.2 (by
    rw [w3a_d v, w3a_d v, Z.1]; exact Z.2.2 _ m.1.2 m.2.1.symm (k <| Subtype.ext ·))))
   (w3a_J (hsph _ m.1.2) (hsph _ u.2) m.2.1.symm)) ▸ r
 have D := w3a_f' q B H hsimp z
 have I u := (vertexDegree_eq_card_filter ..).trans <|
  have A {v} m : G.Adj u v := (w3a_h.1 m).2
  card_bij (fun v m => N u v (A m)) (fun v m => let f := C u v (A m); w3a_h.2 ⟨f.1, f.2.2.2.2.1⟩)
  (fun a p b q e => Subtype.ext (w3a_d' hsimp (by
    have r : IsPosFacet S _ _ _ (N u b _) := C u b (A q); rwa [← e] at r) (C u a (A p)))) fun p m =>
   have h := w3a_h.1 m; (K.2.2 p h.1).elim fun _ ⟨_, _, f⟩ =>
   have d := Q f; have k {y z} (g : IsPosFacet S u.1 y z p) : ∃ a m, N u a (A m) = p := ⟨⟨y,
    g.2.2.1⟩, w3a_h.2 ⟨mem_univ _, E g⟩, (K.1 (C u _ (E g)) g).1⟩
   by rcases (d.2.2.2.2.2.1 _ u.2).1 h.2 with rfl | rfl | rfl; exacts [k f, k d.2.2.2.1,
     k d.2.2.2.2.1]
 exact ⟨⟨w3a_e' q H B, U, X, fun u _ _ p q => head_induction_on (y (z u _ _ p q)) refl fun h
  _ i => h.elim fun _ g => let f := (Q g).2.2.2.2.1; i.trans (single ⟨G.adj_symm (E f), W f⟩), by
  rw [sum_congr rfl fun u _ => (I u).trans (@card_filter _ _ (Classical.decPred _) F),
   sum_coe_sort S (∑ p ∈ F, if inner ℝ · p.1 = p.2 then 1 else 0), sum_comm,
   sum_congr rfl fun p m => (card_filter _ S).symm.trans (hsimp p m), sum_const, smul_eq_mul,
   Fintype.card_coe]; omega⟩, hcard ▸ D, z⟩
/-- For every `n >= 4` and every maximum-volume `n`-point inscribed set `S`, the 1-skeleton
`oneSkeleton S` of `convexHull R S` is a 3-connected planar triangulation (Berman-Hanes
simpliciality, Balinski 3-connectivity, and genus-0 triangular rotation system). -/
theorem maxVolumeInscribed_oneSkeleton_planarTriangulation (n : ℕ) (hn : 4 ≤ n)
    (S : Finset (EuclideanSpace ℝ (Fin 3))) (hS : IsMaxVolumeInscribed n S) :
    IsThreeConnectedPlanarTriangulation (oneSkeleton S) :=
 let ⟨v, s⟩ := maxVolumeInscribed_simplicial hn hS; let ⟨_, _, p, b⟩ := w3a_0 v
 (simplicial_planarTriangulation hn hS.1.1 hS.1.2 p b s).1

section w3b_s
open ENNReal (ofReal)
open ENNReal Finset LinearMap Matrix Metric Prod Real Set
private def w3b_S (B : Finset (EuclideanSpace ℝ (Fin 3))) := ∀ x ∈ B, ‖x‖ = 1
private def w3b_B (B : Finset (EuclideanSpace ℝ (Fin 3))) (r : ℝ) := ball 0 r ⊆ convexHull ℝ
  (SetLike.coe B)
private def w3b_T (B : Finset (EuclideanSpace ℝ (Fin 3))) := ∀ p ∈ facetsOf B, (B.filter fun v =>
  inner ℝ v p.1 = p.2).card = 3
private noncomputable def w3b_A (B p) := p.2 * facetArea B p
private def w3b_5 (a b c : ℝ) (u : ℝ × ℝ) :=
 (1 - u.1 - u.2) * u.1 * a + u.1 * u.2 * b + u.2 * (1 - u.1 - u.2) * c
private lemma w3b_l (u : EuclideanSpace ℝ (Fin 3)) : IsLinearMap ℝ (inner ℝ · u) := ⟨fun _ _ =>
  inner_add_left .., fun _ _ => real_inner_smul_left ..⟩
private lemma w3b_n {n : ℕ} (h : 4 ≤ n) : (0 : ℝ) < n ∧ (1 : ℝ) ≤ n ∧ (0 : ℝ) < √n :=
 let p : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
 ⟨p, Nat.one_le_cast.mpr (by omega), sqrt_pos.mpr p⟩
private lemma w3b_k : (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 3 ∧ 4 ≤ unitBallVolume ∧ (173 / 100 : ℝ) ≤ √3
  ∧ √3 ≤ 7 / 4 ∧ 0 < √3 ∧ 0 < fejesTothConstant ∧ fejesTothConstant ≤ 23 ∧
  fejesTothConstant = 4 * √3 * π ^ 2 / 3 ∧ 2 * √3 * π ≤ 16 := by
 obtain ⟨l, h⟩ := pi_bounds_d4; have t : (0 : ℝ) < 3 := by norm_num1
 have s := sqrt_pos.mpr t; have q := sq_sqrt t.le
 have a : (173 / 100 : ℝ) ≤ √3 := le_of_sq_le_sq (by rw [q]; norm_num1) s.le
 have b : √3 ≤ 7 / 4 := le_of_sq_le_sq (by rw [q]; norm_num1) (by norm_num1)
 have p := pow_le_pow_left₀ pi_pos.le (h.le.trans (by norm_num1 : _ ≤ (63 / 20 : ℝ))) 2
 exact ⟨by norm_num1, t, by unfold unitBallVolume; linarith only [l], a, b, s, div_pos (mul_pos (by
  norm_num1) (sq_pos_of_pos pi_pos)) s, (div_le_iff₀ s).mpr (by
   linarith only [p, a]), (div_eq_div_iff s.ne' t.ne').mpr (by
    linear_combination -4 * π ^ 2 *
   q), by linarith only [mul_le_mul b h.le pi_pos.le (by norm_num1 : (0 : ℝ) ≤ 7 / 4)]⟩
private lemma w3b_3 {x : EuclideanSpace ℝ (Fin 3)} (h : ‖x‖ = 1) : inner ℝ x x = 1 := by
 rw [real_inner_self_eq_norm_sq, h, one_pow]
private lemma w3b_p {x y : EuclideanSpace ℝ (Fin 3)} (b : ‖x‖ = 1) (a : ‖y‖ = 1) : inner ℝ x y = 1
  - ‖x - y‖ ^ 2 / 2 := by
 have h := norm_sub_sq_real x y; rw [b, a] at h; linarith only [h]
private lemma w3b_c {x y : EuclideanSpace ℝ (Fin 3)} (b : ‖x‖ = 1) (a : ‖y‖ = 1) {r : ℝ} (c : ‖x -
  y‖ ≤ r) : 1 - r ^ 2 / 2 ≤ inner ℝ x y := (w3b_p b a).symm ▸ sub_le_sub_left
  (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) c 2) zero_le_two) 1
private lemma w3b_r {x y u : EuclideanSpace ℝ (Fin 3)} {h : ℝ} (i : ‖x‖ = 1) (f : ‖y‖ = 1) (j : ‖u‖
  = 1) (e : inner ℝ x u = h) (d : inner ℝ y u = h) (c : 0 ≤ h) : ‖x - y‖ ^ 2 ≤ 8 * (1 - h) := by
 have a := norm_add_sq_real x y; have b := norm_sub_sq_real x y; rw [i, f] at a b
 have g := pow_le_pow_left₀ (add_nonneg c c) ((by rw [inner_add_left, e, d] : _ = _).trans_le
  ((real_inner_le_norm (x + y) u).trans_eq (by rw [j, mul_one]))) 2
 linarith only [a, b, g, add_sq h h, sq_nonneg (1 - h)]
private lemma w3b_f {B p} (h : p ∈ facetsOf B) : ‖p.1‖ = 1 ∧ (∀ x ∈ B, inner ℝ x p.1 ≤ p.2) ∧ 0 <
  facetArea B p :=
 let ⟨u, s, _⟩ := mem_facetsOf_iff.mp h; ⟨u, s, (facetArea_pos_and_pyramid h 0).1⟩
private lemma w3b_h {B p} (b : w3b_B B (1 / 2)) (h : p ∈ facetsOf B) : 1 / 2 ≤ p.2 ∧ 0 < p.2 := by
 have q := ball_inner_le_of_supp w3b_k.1 b (w3b_f h).1 (w3b_f h).2.1
 rw [inner_zero_left, zero_add] at q; exact ⟨q, w3b_k.1.trans_le q⟩
private lemma w3b_a {B p} (b : w3b_B B (1 / 2)) (h : p ∈ facetsOf B) : 0 ≤ w3b_A B p := mul_nonneg
  (w3b_h b h).2.le (w3b_f h).2.2.le
private lemma w3b_1 {B p} (s : w3b_S B) (h : p ∈ facetsOf B) : p.2 ≤ 1 := by
 obtain ⟨u, -, x, m, -, -, -, -, e, -⟩ := mem_facetsOf_iff.mp h; exact e ▸ ((real_inner_le_norm
  ..).trans_eq (mul_one (1 : ℝ) ▸ congrArg₂ (· * ·) (s x m) u))
private lemma w3b_s {B o} {r t : ℝ} (e : 0 < r) (b : ball o r ⊆ convexHull ℝ (SetLike.coe B)) (d :
  ∀ p ∈ facetsOf B, t ≤ p.2) : w3b_B B t := fun z c => (convexHull_eq_iInter_facetsOf e b).symm ▸
  mem_iInter₂.mpr fun p a => ((real_inner_le_norm z p.1).trans (by
   rw [(w3b_f a).1, mul_one]; exact (mem_ball_zero_iff.mp c).le)).trans (d p a)
private lemma w3b_t {S v} {c r : ℝ} (b : w3b_B S (9 / 10)) (d : 0 ≤ r) (e : r < 9 / 10) (a : ‖v‖ =
  1) (h : ∀ y ∈ S, inner ℝ y v ≤ c) : r ≤ c := by
 have q := inner_le_hull h (b (show r • v ∈ _ by
  rwa [mem_ball_zero_iff, norm_smul, a, Real.norm_of_nonneg d, mul_one]))
 rwa [real_inner_smul_left, w3b_3 a, mul_one] at q
private lemma w3b_e {n : ℕ} (h : 4 ≤ n) (S) : ((2 * n - 4 : ℕ) : ℝ) = 2 * n - 4 ∧ (0 : ℝ) < (2 * n
  - 4 : ℕ) ∧ 3 * polyVolume S = 4 * π - 3 * volumeDeficit S := by
 have q : 4 < 2 * n := by omega
 exact ⟨by rw [Nat.cast_sub q.le, Nat.cast_mul]; rfl, Nat.cast_pos.mpr (Nat.sub_pos_of_lt q), by
  unfold volumeDeficit unitBallVolume; ring1⟩
private lemma w3b_m {B} (s : w3b_S B) : convexHull ℝ (SetLike.coe B) ⊆ closedBall 0 1 ∧ volume
  (convexHull ℝ (SetLike.coe B)) ≠ ⊤ ∧ MeasurableSet (convexHull ℝ (SetLike.coe B)) := by
 have h := convexHull_min (fun x (m : x ∈ B) => mem_closedBall_zero_iff.mpr (s x m).le)
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
 exact ⟨h, ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono h),
  (B.finite_toSet.isClosed_convexHull ℝ).measurableSet⟩
private lemma w3b_g {n : ℕ} (k : 4 ≤ n) {S x q U} (J : IsMaxVolumeInscribed n S) (l : x ∈ S)
  (d : ‖q‖ = 1) (e : q ∉ S.erase x) {v : ℝ} (c : 0 ≤ v) (b : ofReal v ≤ volume U)
  (a : U ⊆ convexHull ℝ (SetLike.coe (insert q (S.erase x))) \
   convexHull ℝ (SetLike.coe (S.erase x))) : v ≤ polyVolume S - polyVolume (S.erase x) := by
 have s : w3b_S (insert q (S.erase x)) := fun y h => (Finset.mem_insert.mp h).elim (· ▸ d)
  fun m => J.1.2 y (mem_of_mem_erase m)
 have m := w3b_m fun y h => s y (mem_insert_of_mem h)
 have r := toReal_mono (w3b_m s).2.1 ((add_le_add_left b _).trans (measure_union (disjoint_left.mpr
  fun _ h => (a h).2) m.2.2 ▸ measure_mono (union_subset (fun _ h => (a h).1) (convexHull_mono
  (coe_subset.mpr (subset_insert ..))))))
 rw [toReal_add ofReal_ne_top m.2.1, toReal_ofReal c] at r
 exact (le_sub_iff_add_le.mpr r).trans (sub_le_sub_right (J.2 _ ⟨by
  rw [card_insert_of_notMem e, card_erase_of_mem l, J.1.1]
  exact Nat.sub_add_cancel (Nat.one_le_of_lt k), s⟩) _)
private lemma w3b_d {S U} (s : w3b_S S) (a : U ⊆ ball 0 1 \ convexHull ℝ (SetLike.coe S)) {v : ℝ}
  (c : 0 ≤ v) (b : ofReal v ≤ volume U) : v ≤ volumeDeficit S := by
 obtain ⟨f, e, d⟩ := w3b_m s; have r := toReal_mono ofReal_ne_top <| (add_le_add_left b _).trans
  <| measure_union (disjoint_left.mpr fun _ h => (a h).2) d ▸ (measure_mono (union_subset (fun _
  h => ball_subset_closedBall (a h).1) f)).trans <| by
   rw [← ball_union_sphere, ← unitBallVolume_eq]
   exact (measure_union_le ..).trans_eq (by rw [Measure.addHaar_sphere, add_zero])
 rw [toReal_ofReal (zero_le_four.trans w3b_k.2.2.1), toReal_add ofReal_ne_top e, toReal_ofReal c]
  at r; exact le_sub_iff_add_le.mpr r
private lemma w3b_o (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (h : 0 ≤ r) : volume (ball x r) = ofReal
  (unitBallVolume * r ^ 3) := by
 have b := unitBallVolume_eq
 simp only [EuclideanSpace.volume_ball, Fintype.card_fin, ofReal_one, one_pow, one_mul] at b ⊢
 rw [b, ← ofReal_pow h, ← ofReal_mul (pow_nonneg h 3), mul_comm (r ^ 3)]
private lemma w3b_i (a : EuclideanSpace ℝ (Fin 3)) (s) : convexHull ℝ (insert a (convexHull ℝ s)) =
  convexHull ℝ (insert a s) := (convexHull_min (insert_subset (subset_convexHull ℝ _
  (Set.mem_insert ..)) (convexHull_mono (subset_insert a s))) (convex_convexHull ℝ _)).antisymm
  (convexHull_mono (insert_subset_insert (subset_convexHull ℝ s)))
private lemma w3b_H {S x y z p} (g : w3b_T S) (f : IsPosFacet S x y z p) : facetArea S p =
  ‖crossVec (y - x) (z - x)‖ / 2 ∧ 16 * facetArea S p ^ 2 = 2 * (‖y - x‖ ^ 2 * ‖z - y‖ ^ 2 + ‖z -
  y‖ ^ 2 * ‖x - z‖ ^ 2 + ‖x - z‖ ^ 2 * ‖y - x‖ ^ 2) - ‖y - x‖ ^ 4 - ‖z - y‖ ^ 4 - ‖x - z‖ ^ 4 ∧ 4
  * √3 * facetArea S p + ((‖y - x‖ - ‖z - y‖) ^ 2 + (‖z - y‖ - ‖x - z‖) ^ 2 + (‖x - z‖ - ‖y -
  x‖) ^ 2) ≤ ‖y - x‖ ^ 2 + ‖z - y‖ ^ 2 + ‖x - z‖ ^ 2 := by
 classical
 have b := isPosFacet_basic g f; obtain ⟨e, -, i⟩ := w3b_f f.1; set A := facetArea S p
 have c : A = ‖crossVec (y - x) (z - x)‖ / 2 := by
  have q := (facetArea_pos_and_pyramid f.1 (x + p.1)).2.1; unfold facetSet at q
  rw [w3b_i, show (S.filter fun v => inner ℝ v p.1 = p.2) = {x, y, z} from ext fun v => by
    simp only [mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => (b.2.2.2.2.2.1 v h.1).mp h.2, by
     rintro (rfl|rfl|rfl); exacts
     [⟨f.2.1, f.2.2.2.2.1⟩, ⟨f.2.2.1, f.2.2.2.2.2.1⟩, ⟨f.2.2.2.1, f.2.2.2.2.2.2.1⟩]⟩,
   coe_insert, coe_pair, Set.insert_comm (x + p.1) x, volume_tetrahedron, add_sub_cancel_left,
   ← (crossVec_props ..).2.2.1, b.2.2.2.2.2.2, inner_add_left, real_inner_smul_right,
   f.2.2.2.2.1, w3b_3 e, mul_one, add_sub_cancel_left, abs_one,
   mul_one, abs_of_nonneg (norm_nonneg _)] at q
  linear_combination -3 * (ofReal_eq_ofReal_iff (div_nonneg (norm_nonneg _) (by norm_num1))
   (mul_nonneg (by norm_num1) i.le)).mp q
 set u := ‖y - x‖; set v := ‖z - y‖; set w := ‖x - z‖; have a : 16 * A ^ 2 = 2 * (u ^ 2 * v ^ 2 +
  v ^ 2 * w ^ 2 + w ^ 2 * u ^ 2) - u ^ 4 - v ^ 4 - w ^ 4 := by
  have d := norm_sub_rev z x; have h := norm_sub_sq_real (z - x) (y - x)
  rw [sub_sub_sub_cancel_right, d, real_inner_comm] at h
  rw [c, div_pow, (crossVec_props (y - x) (z - x) 0).2.2.2.1, d]
  linear_combination -(u ^ 2 + w ^ 2 - v ^ 2 + 2 * inner ℝ (y - x) (z - x)) * h
 have t (o q r : EuclideanSpace ℝ (Fin 3)) : 0 ≤ ‖r - q‖ + ‖o - r‖ - ‖q - o‖ := by
  simpa only [sub_nonneg, norm_sub_rev q r, norm_sub_rev r o] using
   norm_sub_le_norm_sub_add_norm_sub q r o
 refine ⟨c, a, le_sub_iff_add_le.mp (le_of_sq_le_sq (sub_nonneg.mp ?_) (by
  linarith only [mul_nonneg (t x y z) (t y z x), mul_nonneg (t y z x) (t z x y), mul_nonneg (t z
   x y) (t x y z)]))⟩
 rw [show (u ^ 2 + v ^ 2 + w ^ 2 - ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2)) ^ 2 - (4 * √3 * A) ^
  2 = 2 * ((u - v) ^ 2 * (u + v - w) ^ 2 + (v - w) ^ 2 * (v + w - u) ^ 2 + (w - u) ^ 2 * (w + u -
  v) ^ 2) by
  linear_combination -16 * A ^ 2 * sq_sqrt w3b_k.2.1.le - 3 * a]
 have f (x y : ℝ) := mul_nonneg (sq_nonneg x) (sq_nonneg y)
 exact mul_nonneg zero_le_two (add_nonneg (add_nonneg (f ..) (f ..)) (f ..))
private lemma w3b_j {B p q} (b : w3b_B B (1 / 2)) (d : p ∈ facetsOf B) (c : q ∈ facetsOf B) (ne : p
  ≠ q) {X Y} (h : ∀ v ∈ X, inner ℝ v (p.2 • q.1 - q.2 • p.1) ≤ 0) (g : ∀ v ∈ Y, inner ℝ v (q.2 •
  p.1 - p.2 • q.1) ≤ 0) : AEDisjoint volume X Y := by
 have f := (w3b_h b d).2; have a := (w3b_h b c).2
 refine measure_mono_null (fun v ⟨x, y⟩ => Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
  ((h v x).antisymm (neg_nonpos.mp (by rw [← inner_neg_right, neg_sub]; exact g v y))))
  (Measure.addHaar_submodule volume _ fun t => ne ?_)
 have e := sub_eq_zero.mp (inner_self_eq_zero.mp
  (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (t ▸ Submodule.mem_top)))
 have n := congrArg norm e; simp only [norm_smul, (w3b_f d).1, (w3b_f c).1, mul_one,
  Real.norm_of_nonneg f.le, Real.norm_of_nonneg a.le] at n
 exact Prod.ext (smul_right_injective _ a.ne' (n ▸ e)).symm n
private lemma w3b_2 {B p} (b : w3b_B B (1 / 2)) (h : p ∈ facetsOf B) : volume (convexHull ℝ (insert
  0 (facetSet B p))) = ofReal (w3b_A B p / 3) := (facetArea_pos_and_pyramid h 0).2.1.trans (by
  rw [inner_zero_left, zero_sub, abs_neg, abs_of_pos (w3b_h b h).2]
  exact congrArg ofReal (by unfold w3b_A; ring1))
private lemma w3b_y {B T} {M : Set (EuclideanSpace ℝ (Fin 3))} (b : w3b_B B (1 / 2)) (a : T ⊆
  facetsOf B) (f : Convex ℝ M) (i : 0 ∈ M) (g : ∀ p ∈ T, ∀ x ∈ B, inner ℝ x p.1 = p.2 → x ∈ M) :
  ofReal (∑ p ∈ T, w3b_A B p / 3) ≤ volume M := by
 classical
 have le {p q} (d : p ∈ facetsOf B) (e : q ∈ facetsOf B) : ∀ v ∈ convexHull ℝ (insert 0 (facetSet
  B p)), inner ℝ v (p.2 • q.1 - q.2 • p.1) ≤ 0 := by
  let c := convex_halfSpace_le (w3b_l (p.2 • q.1 - q.2 • p.1)) 0
  exact convexHull_min (insert_subset (by change inner ℝ 0 _ ≤ 0; rw [inner_zero_left])
  (convexHull_min (fun x m => by
    change inner ℝ x _ ≤ 0; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
     (mem_filter.mp m).2, mul_comm q.2, ← mul_sub]; exact mul_nonpos_of_nonneg_of_nonpos
     (w3b_h b d).2.le (sub_nonpos.mpr ((w3b_f e).2.1 x (mem_filter.mp m).1))) c)) c
 rw [ofReal_sum_of_nonneg fun p h => div_nonneg (w3b_a b (a h)) w3b_k.2.1.le, sum_congr rfl fun p
  h => (w3b_2 b (a h)).symm, ← measure_biUnion_finset₀ (fun p d q e j => w3b_j b (a d) (a e) j
  (le (a d) (a e)) (le (a e) (a d))) fun p _ => by
   unfold facetSet; rw [w3b_i, ← coe_insert]
   exact ((Finset.finite_toSet _).isClosed_convexHull ℝ).measurableSet.nullMeasurableSet]
 exact measure_mono (iUnion₂_subset fun p d => convexHull_min (insert_subset i (convexHull_min
  (fun x h => g p d x (mem_filter.mp h).1 (mem_filter.mp h).2) f)) f)
private lemma w3b_q {B T x} {R : ℝ} (t : w3b_S B) (u : w3b_B B (1 / 2)) (w : T ⊆ facetsOf B) (d :
  ‖x‖ = 1) (a : 0 < R) (n : R ≤ 1) (l : ∀ q ∈ T, ∀ v ∈ B, inner ℝ v q.1 = q.2 → ‖v - x‖ ≤ R) : ∑
  q ∈ T, w3b_A B q ≤ 12 * R ^ 2 := by
 obtain ⟨e, g⟩ := exists_unit_perp x d; obtain ⟨O, y⟩ := onbOf3 g
 let f : _ →ₗ[ℝ] Fin 3 → ℝ := (WithLp.linearEquiv 2 ℝ _).toLinearMap.comp O.repr.toLinearMap
 let s (i : Fin 3) := if i = 2 then Set.Icc 0 1 else Set.Icc (-R) R
 have p (i) : MeasurableSet (s i) := by dsimp only [s]; split_ifs <;> exact measurableSet_Icc
 have r := w3b_y u w (M := f ⁻¹' univ.pi s) ((convex_pi fun _ _ => by
   dsimp only [s]; split_ifs <;> exact convex_Icc ..).linear_preimage f)
  (fun i _ => by
   simp only [s, map_zero, Pi.zero_apply]; split_ifs
   · exact ⟨le_rfl, zero_le_one⟩
   · exact ⟨neg_nonpos.mpr a.le, a.le⟩) fun q m v b j i _ => by
  have k := t v b; have z : f v i = inner ℝ v (![e, crossVec x e, x] i) := by
   change (O.repr v) i = _; rw [O.repr_apply_apply, y, real_inner_comm]
  dsimp only [s]; rw [z]; split_ifs with h
  · rw [h, vec3_two]; exact ⟨(by
     linarith only [sq R ▸ mul_le_one₀ n a.le n] : 0 ≤ 1 - R ^ 2 / 2).trans (w3b_c k d (l q m v
      b j)), (real_inner_le_norm v x).trans_eq (by rw [k, d, mul_one])⟩
  · have o : inner ℝ x (![e, crossVec x e, x] i) = 0 := vec3_two e (crossVec x e) x ▸ g.2
     (Ne.symm h)
    rw [← sub_zero (inner ℝ v _), ← o, ← inner_sub_left]
    exact abs_le.mp ((abs_real_inner_le_norm ..).trans (by
     rw [g.1 i, mul_one]; exact l q m v b j))
 have c := sub_nonneg.mpr (neg_le_self a.le)
 rw [show (f : _ → _) = (MeasurableEquiv.toLp 2 _).symm ∘ O.repr from rfl,
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).comp
  O.repr.measurePreserving).measure_preimage (MeasurableSet.univ_pi p).nullMeasurableSet,
  volume_pi, Measure.pi_pi, Fin.prod_univ_three] at r; simp only [s, Fin.isValue, Fin.ext_iff,
  Fin.val_zero, Fin.val_one, Fin.val_two, (by norm_num1 : 0 ≠ 2), (by norm_num1 : 1 ≠ 2),
  ↓reduceIte, Real.volume_Icc, sub_zero, ofReal_one, mul_one, ← ofReal_mul c,
  ofReal_le_ofReal_iff (mul_nonneg c c), ← Finset.sum_div, div_le_iff₀ w3b_k.2.1] at r
 exact r.trans_eq (by ring1)
private lemma w3b_v {B} (J : w3b_S B) (a : w3b_B B (1 / 2)) : ∑ q ∈ facetsOf B, w3b_A B q = 3 *
  polyVolume B := by
 classical
 let F := facetsOf B; have b {q} (h : q ∈ F) := (w3b_h a h).2
 have C (q) (h : q ∈ F) := div_nonneg (w3b_a a h) w3b_k.2.1.le; have K := w3b_y a (fun _ h => h)
  (convex_convexHull ℝ _) (a (mem_ball_self w3b_k.1)) fun _ _ x h _ => subset_convexHull ℝ _ h
 have u {z} (h : ∀ p ∈ F, inner ℝ z p.1 ≤ p.2) : z ∈ convexHull ℝ (SetLike.coe B) :=
  (convexHull_eq_iInter_facetsOf w3b_k.1 a).symm ▸ mem_iInter₂.mpr h
 have le : volume (convexHull ℝ (SetLike.coe B)) ≤ ofReal (∑ q ∈ F, w3b_A B q / 3) := by
  rw [ofReal_sum_of_nonneg C, ← measure_sdiff_null (measure_singleton (0 : EuclideanSpace ℝ _))]
  refine (measure_mono fun v (A : v ∈ _ ∧ v ≠ 0) => ?_).trans
   ((measure_biUnion_finset_le ..).trans_eq (sum_congr rfl fun q h => w3b_2 a h))
  have s := norm_pos_iff.mpr A.2; have D := div_nonneg zero_le_two s.le
  obtain ⟨q, i, H⟩ : ∃ q ∈ F, 0 < inner ℝ v q.1 := not_not.mp fun I => by
   have h := mem_closedBall_zero_iff.mp ((w3b_m J).1 (u fun p c =>
    (real_inner_smul_left ..).trans_le ((mul_nonpos_of_nonneg_of_nonpos D (le_of_not_gt fun h
    => I ⟨p, c, h⟩)).trans (b c).le)))
   rw [norm_smul, Real.norm_of_nonneg D, div_mul_cancel₀ _ s.ne'] at h
   exact absurd h (by norm_num1)
  obtain ⟨m, d, t⟩ := F.exists_max_image (fun p => inner ℝ v p.1 / p.2) ⟨q, i⟩
  set g := inner ℝ v m.1 / m.2; have f := (div_pos H (b i)).trans_le (t q i)
  obtain ⟨w, r, o, l⟩ := mem_convexHull'.mp (u fun p c =>
   (real_inner_smul_left ..).trans_le ((inv_mul_le_iff₀ f).mpr ((div_le_iff₀ (b c)).mp (t p c))))
  have j (x) (k : x ∈ B) (E : x ∉ B.filter fun y => inner ℝ y m.1 = m.2) : w x = 0 :=
   (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun y h => mul_nonneg (r y h) (sub_nonneg.mpr
   ((w3b_f d).2.1 y h))).mp (by
     have G : 0 < inner ℝ v m.1 := by rwa [lt_div_iff₀ (b d), zero_mul] at f
     simp only [mul_sub, sum_sub_distrib, ← sum_mul, o, one_mul, ← real_inner_smul_left, ←
      sum_inner, l]; rw [real_inner_smul_left, inv_div, div_mul_cancel₀ _ G.ne', sub_self])
       x
       k)).resolve_right
    (sub_ne_zero.mpr fun e => E (mem_filter.mpr ⟨k, e.symm⟩))
  refine mem_iUnion₂.mpr ⟨m, d, ?_⟩
  simpa only [smul_zero, zero_add, smul_smul, mul_inv_cancel₀ f.ne', one_smul] using
   convex_convexHull ℝ (insert 0 (facetSet B m)) (subset_convexHull ℝ _ (Set.mem_insert 0 _))
   (subset_convexHull ℝ _ (Set.mem_insert_of_mem 0 (mem_convexHull'.mpr ⟨w, fun x h => r x
   (mem_filter.mp h).1, (sum_subset (filter_subset ..) j).trans o, (sum_subset
   (filter_subset ..) fun x h n => by rw [j x h n, zero_smul]).trans l⟩))) (sub_nonneg.mpr
   ((div_le_one (b d)).mpr (inner_le_hull (w3b_f d).2.1 A.1))) f.le (sub_add_cancel 1 g)
 have e := congrArg ENNReal.toReal (K.antisymm le)
 rw [toReal_ofReal (sum_nonneg C), ← Finset.sum_div] at e; unfold polyVolume; linear_combination 3 * e
private noncomputable def w3b_w (S) (p) := by
 classical exact if h : ∃ x y z, IsPosFacet S x y z p then (h.choose, h.choose_spec.choose,
  h.choose_spec.choose_spec.choose) else (0, 0, 0)
private noncomputable def w3b_P (S p) := let f := w3b_w S p; ‖f.2.1 - f.1‖ ^ 2 + ‖f.2.2 - f.2.1‖ ^ 2
  + ‖f.1 - f.2.2‖ ^ 2
private noncomputable def w3b_Q (S p) := let f := w3b_w S p; (‖f.2.1 - f.1‖ - ‖f.2.2 - f.2.1‖) ^ 2 +
  (‖f.2.2 - f.2.1‖ - ‖f.1 - f.2.2‖) ^ 2 + (‖f.1 - f.2.2‖ - ‖f.2.1 - f.1‖) ^ 2
private lemma w3b_0 (S p) : 0 ≤ w3b_P S p ∧ 0 ≤ w3b_Q S p :=
 let g (a b c : ℝ) := add_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)) (sq_nonneg c)
 ⟨g .., g ..⟩
private lemma w3b_F {S p} (s : w3b_S S) (b : w3b_B S (1 / 2)) (t : w3b_T S) (h : p ∈ facetsOf S) :
  IsPosFacet S (w3b_w S p).1 (w3b_w S p).2.1 (w3b_w S p).2.2 p := by
 have q := (simplicial_edge_iff_posFacet w3b_k.1 b s t).2.2 p h
 unfold w3b_w; rw [dif_pos q]; exact q.choose_spec.choose_spec.choose_spec
private lemma w3b_Y {S u v z p} (s : w3b_S S) (l : w3b_B S (1 / 2)) (t : w3b_T S) (f : IsPosFacet S
  u v z p) : let w := w3b_w S p; (u, v) = (w.1, w.2.1) ∨ (u, v) = (w.2.1, w.2.2) ∨ (u, v) =
  (w.2.2, w.1) := by
 have k := w3b_F s l t f.1; have b := isPosFacet_basic t k; have i := isPosFacet_basic t f
 have h {a c d} (j : IsPosFacet S a c d p) (g : u = c) (e : v = a) : False := by
  rcases ((isPosFacet_basic t j).2.2.2.2.2.1 z f.2.2.2.1).mp f.2.2.2.2.2.2.1 with rfl|rfl|rfl
  · exact i.2.1 e
  · exact i.2.2.1 g.symm
  · have q := f.2.2.2.2.2.2.2; rw [g, e, show tripleProduct (a - c) (z - c) p.1 = -tripleProduct
     (c - a) (z - a) p.1 by simp only [tripleProduct, PiLp.sub_apply]; ring1] at q
    exact (neg_pos.mp q).not_gt j.2.2.2.2.2.2.2
 rcases (b.2.2.2.2.2.1 u f.2.1).mp f.2.2.2.2.1 with g|g|g <;>
  rcases (b.2.2.2.2.2.1 v f.2.2.1).mp f.2.2.2.2.2.1 with e|e|e <;> first
  | exact (i.1 (g.trans e.symm)).elim | exact Or.inl (Prod.ext g e)
  | exact Or.inr (Or.inl (Prod.ext g e)) | exact Or.inr (Or.inr (Prod.ext g e))
  | exact (h k g e).elim | exact (h b.2.2.2.1 g e).elim | exact (h b.2.2.2.2.1 g e).elim
private lemma w3b_4 {S x y z p} (H : w3b_S S) (C : w3b_B S (1 / 2)) (P : w3b_T S)
  (f : IsPosFacet S x y z p) {K} (hK : ∀ v ∈ ball 0 1, p.2 < inner ℝ v p.1 →
   (∀ r ∈ facetsOf S, inner ℝ v (p.2 • r.1 - r.2 • p.1) ≤ 0) → v ∈ K) :
  ofReal (2 * facetArea S p / p.2 ^ 2) * ∫⁻ u in stdTriSet false,
   ofReal (p.2 ^ 3 / 2 * w3b_5 (‖y - x‖ ^ 2) (‖z - y‖ ^ 2) (‖x - z‖ ^ 2) u) ≤ volume K := by
 have g (a b : ℝ) := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (sq_nonneg a))
  (sq_nonneg b)
 have G a b := sqrt_pos.mpr (g a b); have Q := f.1; have j := (w3b_h C Q).2
 have J := sq_pos_of_pos j; obtain ⟨l, -, W⟩ := w3b_f Q
 obtain ⟨e, D⟩ := exists_unit_perp p.1 l; set d := crossVec p.1 e
 let T := stdTriSet false; set m := p.2 ^ 3 / 2; have V := isPosFacet_basic P f
 let i v : ℝ × ℝ := (inner ℝ v e / p.2, inner ℝ v d / p.2)
 let L := (LinearMap.fst ℝ ℝ ℝ).smulRight (i y - i x) +
  (LinearMap.snd ℝ ℝ ℝ).smulRight (i z - i x)
 have dt : |L.det| = 2 * facetArea S p / p.2 ^ 2 := by
  let B := Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm
  set u := y - x; set v := z - x
  have cr : inner ℝ p.1 (crossVec u v) = inner ℝ u e * inner ℝ v d -
    inner ℝ v e * inner ℝ u d := by
   rw [← (crossVec_onb_eq D).1, inner3_eq, inner3_eq u, inner3_eq v, inner3_eq u, inner3_eq v]
   change (e 1 * d 2 - e 2 * d 1) * (u 1 * v 2 - u 2 * v 1) + (e 2 * d 0 - e 0 * d 2) *
    (u 2 * v 0 - u 0 * v 2) + (e 0 * d 1 - e 1 * d 0) * (u 0 * v 1 - u 1 * v 0) = _; ring1
  rw [← det_toMatrix B, det_fin_two, show L.toMatrix B B 0 0 *
   L.toMatrix B B 1 1 - L.toMatrix B B 0 1 * L.toMatrix B B 1 0 =
   inner ℝ p.1 (crossVec u v) / p.2 ^ 2 by
   change (1 * ((i y).1 - (i x).1) + 0 * _) * (0 * _ + 1 * ((i z).2 - (i x).2)) -
    (0 * _ + 1 * ((i z).1 - (i x).1)) * (1 * ((i y).2 - (i x).2) + 0 * _) = _
   simp only [i, u, v, one_mul, zero_mul, add_zero, zero_add, ← sub_div, ← inner_sub_left,
    div_mul_div_comm, ← sq, cr], V.2.2.2.2.2.2, real_inner_smul_right, w3b_3 l, mul_one,
   (w3b_H P f).1, abs_div, abs_of_nonneg (norm_nonneg _), abs_of_pos J,
   mul_div_cancel₀ _ two_ne_zero]
 have R : L.det ≠ 0 := fun h => (div_pos (mul_pos two_pos W) J).ne' (by rw [← dt, h, abs_zero])
 let E := (L.equivOfDetNeZero R).toContinuousLinearEquiv.toHomeomorph
 have oL : IsOpen (L '' T) := E.isOpenMap _ (isOpen_stdTriSet false)
 let U := (· + i x) '' (L '' T); have mU := ((isOpenMap_add_right (i x)) _ oL).measurableSet
 let o (w : ℝ × ℝ) := p.2 * √(1 + w.1 ^ 2 + w.2 ^ 2)
 let A := w3b_5 (‖y - x‖ ^ 2) (‖z - y‖ ^ 2) (‖x - z‖ ^ 2)
 have X (u) : p.2 • ((L u + i x).1 • e + (L u + i x).2 • d + p.1) =
   (1 - u.1 - u.2) • x + u.1 • y + u.2 • z := by
  have c (a b r : ℝ) : p.2 * (u.1 * (b / p.2 - a / p.2) + u.2 * (r / p.2 - a / p.2) +
    a / p.2) = (1 - u.1 - u.2) * a + u.1 * b + u.2 * r := by
   simp only [mul_add, mul_sub, mul_left_comm p.2, mul_div_cancel₀ _ j.ne']; ring1
  rw [onb_expand D ((1 - u.1 - u.2) • x + u.1 • y + u.2 • z)]
  simp only [L, i, LinearMap.add_apply, smulRight_apply, fst_apply,
   snd_apply, fst_add, snd_add, smul_fst, smul_snd,
   fst_sub, snd_sub, smul_eq_mul, smul_add, smul_smul, inner_add_left,
   real_inner_smul_left, f.2.2.2.2.1, f.2.2.2.2.2.1, f.2.2.2.2.2.2.1, c,
   show (1 - u.1 - u.2) * p.2 + u.1 * p.2 + u.2 * p.2 = p.2 by ring1]
 have Y {u} (q : u ∈ T) : o (L u + i x) ^ 2 = 1 - A u ∧ 0 < A u ∧ o (L u + i x) < 1 := by
  set w := L u + i x; have n := congrArg (fun v => ‖v‖ ^ 2) (X u); change ‖_‖ ^ 2 = ‖_‖ ^ 2 at n
  rw [norm_smul, Real.norm_of_nonneg j.le, mul_pow, ← one_smul ℝ p.1, (onb_lin D _ _ 1).2.2.2,
   one_pow, add_comm _ (1 : ℝ), ← add_assoc, ← sq_sqrt (g ..).le, ← mul_pow, norm_add_sq_real,
   norm_add_sq_real, inner_add_left] at n
  have N := H x f.2.1; have M := H y f.2.2.1; have S1 := H z f.2.2.2.1
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
   real_inner_smul_right, N, M, S1, w3b_p N M, w3b_p N S1, w3b_p M S1, norm_sub_rev x y,
   norm_sub_rev y z] at n
  replace n : o w ^ 2 = 1 - A u := (mul_pow ..).trans (n.trans (by dsimp only [A, w3b_5]; ring1))
  have u0 : 0 < 1 - u.1 - u.2 := sub_sub (1 : ℝ) u.1 u.2 ▸ sub_pos.mpr q.2.2
  have F : 0 < A u := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos
   (mul_pos u0 q.1) (sq_pos_of_pos (norm_sub_pos_iff.mpr V.1.symm))) (mul_nonneg
   (mul_nonneg q.1.le q.2.1.le) (sq_nonneg _))) (mul_nonneg (mul_nonneg q.2.1.le u0.le)
   (sq_nonneg _))
  exact ⟨n, F, lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [n, one_pow]; exact sub_lt_self 1 F)⟩
 have sub : volume ((fun q : Fin 3 → ℝ => (q 2 * (√(1 + q 0 ^ 2 + q 1 ^ 2))⁻¹) •
   (q 0 • e + q 1 • d + p.1)) '' {q | (q 0, q 1) ∈ U ∧ o (q 0, q 1) < q 2 ∧ q 2 < 1}) ≤
   volume K := measure_mono (by
  rintro _ ⟨q, ⟨⟨_, ⟨u, ⟨O, Z, u3⟩, rfl⟩, qw⟩, I, q1⟩, rfl⟩
  have s1 := G (q 0) (q 1); have v0 := mul_nonneg ((mul_pos j s1).trans I).le
   (inv_nonneg.mpr s1.le)
  have h1 := (onb_lin D (q 0) (q 1) 1).2.2.1; have h2 := (onb_lin D (q 0) (q 1) 1).2.2.2
  rw [one_smul] at h1 h2; refine hK _ (mem_ball_zero_iff.mpr ?_) ?_ fun r hr => ?_
  · rwa [norm_smul, Real.norm_of_nonneg v0, ← sqrt_sq (norm_nonneg _), h2, one_pow,
     add_comm _ (1 : ℝ), ← add_assoc, mul_assoc, inv_mul_cancel₀ s1.ne', mul_one]
  · rwa [real_inner_smul_left, h1, mul_one, lt_mul_inv_iff₀ s1]
  · have h := (congrArg (inner ℝ · (p.2 • r.1 - r.2 • p.1)) (X u)).trans (by
     simp only [inner_add_left, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      f.2.2.2.2.1, f.2.2.2.2.2.1, f.2.2.2.2.2.2.1]; rfl)
    dsimp only at qw; rw [qw, real_inner_smul_left] at h; rw [real_inner_smul_left]
    have k {v} (hv : v ∈ S) {t} (ht : 0 ≤ t) : t * (p.2 * inner ℝ v r.1 - r.2 * p.2) ≤ 0 :=
     mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr (mul_comm r.2 p.2 ▸
      mul_le_mul_of_nonneg_left ((w3b_f hr).2.1 v hv) j.le))
    exact mul_nonpos_of_nonneg_of_nonpos v0 (nonpos_of_mul_nonpos_right (by
     linarith only [h, k f.2.1 (sub_sub (1 : ℝ) u.1 u.2 ▸ sub_nonneg.mpr u3.le),
      k f.2.2.1 O.le, k f.2.2.2.1 Z.le]) j))
 have ms : Measurable fun w : ℝ × ℝ => √(1 + w.1 ^ 2 + w.2 ^ 2) :=
  ((measurable_const.add (measurable_fst.pow_const 2)).add (measurable_snd.pow_const 2)).sqrt
 have ma : Measurable o := measurable_const.mul ms
 rw [volume_frameGnomCone_region e d p.1 D U mU o _ ma measurable_const (fun _ _ =>
  (mul_pos j (G ..)).le) (by rintro _ ⟨_, ⟨u, q, rfl⟩, rfl⟩; exact (Y q).2.2.le),
  ← (measurePreserving_add_right volume (i x)).setLIntegral_comp_emb
   (Homeomorph.addRight _).measurableEmbedding] at sub
 have h1 := setLIntegral_map oL.measurableSet (((((measurable_const (a := (1 : ℝ) ^ 3).sub
  (ma.pow_const 3)).div_const 3).mul (ms.inv.pow_const 3)).ennreal_ofReal).comp
  (measurable_add_const (i x))) L.toContinuousLinearMap.measurable (μ := volume)
 rw [show (L.toContinuousLinearMap : _ → _) = L from rfl,
  Measure.map_linearMap_addHaar_eq_smul_addHaar volume R, setLIntegral_smul_measure,
  smul_eq_mul, abs_inv, preimage_image_eq _ (show Function.Injective L from E.injective)] at h1
 have ig : ∫⁻ u in T, ofReal (m * A u) ≤ ∫⁻ u in T, ofReal ((1 ^ 3 - o (L u + i x) ^ 3) / 3 *
   (√(1 + (L u + i x).1 ^ 2 + (L u + i x).2 ^ 2))⁻¹ ^ 3) :=
  setLIntegral_mono' (isOpen_stdTriSet false).measurableSet fun u q => ofReal_le_ofReal (by
   obtain ⟨n, F, -⟩ := Y q; set w := L u + i x; set a := o w; set s := A u
   have ap := mul_pos j (G w.1 w.2)
   have r1 : 1 + s / 2 ≤ a⁻¹ := one_div a ▸ (le_div_iff₀ ap).mpr (le_of_sq_le_sq (by
    rw [mul_pow, n]; linarith only [sq_nonneg s, pow_nonneg F.le 3]) zero_le_one)
   rw [show (√(1 + w.1 ^ 2 + w.2 ^ 2))⁻¹ = p.2 * a⁻¹ by
     dsimp only [a, o]; rw [mul_inv, mul_inv_cancel_left₀ j.ne'],
    show (1 ^ 3 - a ^ 3) / 3 * (p.2 * a⁻¹) ^ 3 = p.2 ^ 3 / 3 * (a⁻¹ ^ 3 - (a * a⁻¹) ^ 3) by
     ring1, mul_inv_cancel₀ ap.ne', one_pow]
   exact (show m * s = p.2 ^ 3 / 3 * (3 / 2 * s) by dsimp only [m]; ring1).trans_le
    (mul_le_mul_of_nonneg_left (by
     linarith only [pow_le_pow_left₀ (add_nonneg zero_le_one (half_pos F).le) r1 3,
      sq_nonneg s, pow_nonneg F.le 3]) (div_nonneg (pow_nonneg j.le 3) w3b_k.2.1.le)))
 refine (dt ▸ mul_le_mul_right ig (ofReal |L.det|)).trans (le_of_eq_of_le ?_ sub)
 change _ = ∫⁻ u in T, ofReal ((1 ^ 3 - o (L u + i x) ^ 3) / 3 *
  (√(1 + (L u + i x).1 ^ 2 + (L u + i x).2 ^ 2))⁻¹ ^ 3) at h1
 rw [← h1, ← dt, ← mul_assoc, ← ofReal_mul (abs_nonneg _), mul_inv_cancel₀ (abs_ne_zero.mpr R),
  ofReal_one, one_mul]; rfl
private lemma w3b_C {S p} (H : w3b_S S) (d : w3b_B S (1 / 2)) (P : w3b_T S) (Q : p ∈ facetsOf S) :
  ∃ C, MeasurableSet C ∧ C ⊆ ball 0 1 \ convexHull ℝ (SetLike.coe S) ∧ (∀ r ∈ facetsOf S, ∀ v ∈
  C, inner ℝ v (p.2 • r.1 - r.2 • p.1) ≤ 0) ∧ ofReal (w3b_A S p * w3b_P S p / 24) ≤ volume C := by
 classical
 have j := (w3b_h d Q).2; have J := sq_pos_of_pos j; obtain ⟨-, su, W⟩ := w3b_f Q
 let K := ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ ({v | p.2 < inner ℝ v p.1} ∩
  ⋂ r ∈ facetsOf S, {v | inner ℝ v (p.2 • r.1 - r.2 • p.1) ≤ 0})
 refine ⟨K, (measurableSet_ball (ε := 1)).inter
  ((isOpen_lt (f := fun _ => p.2) (g := (inner ℝ · p.1)) continuous_const
   (continuous_id.inner continuous_const)).measurableSet.inter
  ((facetsOf S).measurableSet_biInter fun r _ => (isClosed_le
   (f := (inner ℝ · (p.2 • r.1 - r.2 • p.1))) (g := fun _ => 0)
   (continuous_id.inner continuous_const) continuous_const).measurableSet)),
  fun _ h => ⟨h.1, fun k => (inner_le_hull su k).not_gt h.2.1⟩,
  fun r hr _ h => mem_iInter₂.mp h.2.2 r hr, ?_⟩
 have e v a b c : v ∈ K := ⟨a, b, mem_iInter₂.mpr c⟩
 have f := w3b_F H d P Q; have i := isPosFacet_basic P f
 set m := p.2 ^ 3 / 2; have l := div_nonneg (pow_nonneg j.le 3) zero_le_two
 have mu : Measurable fun u : ℝ × ℝ => 1 - u.1 - u.2 :=
  (measurable_const.sub measurable_fst).sub measurable_snd
 have n (a b c : ℝ) : Measurable (w3b_5 a b c) := (((mu.mul measurable_fst).mul_const a).add
  ((measurable_fst.mul measurable_snd).mul_const b)).add ((measurable_snd.mul mu).mul_const c)
 have o (a b c) := ((n a b c).const_mul m).ennreal_ofReal
 have s (t : ENNReal) : t + t + t = 3 * t := by rw [← two_mul, ← add_one_mul, two_add_one_eq_three]
 set k := 2 * facetArea S p / p.2 ^ 2; have w := div_nonneg (mul_nonneg zero_le_two W.le) J.le
 have A := mul_nonneg l (w3b_0 S p).1
 have B := add_le_add (add_le_add (w3b_4 H d P f e) (w3b_4 H d P i.2.2.2.1 e))
   (w3b_4 H d P i.2.2.2.2.1 e)
 have D : ofReal k * (ofReal (m * w3b_P S p) * ofReal (1 / 8)) =
   3 * ofReal (w3b_A S p * w3b_P S p / 24) := by
  rw [← mul_assoc, ← ofReal_mul w, ← ofReal_mul (mul_nonneg w A), ← ofReal_ofNat 3,
   ← ofReal_mul w3b_k.2.1.le]; congr 1
  rw [w3b_A, div_mul_eq_mul_div, show 2 * facetArea S p * (m * w3b_P S p) =
   p.2 ^ 2 * (p.2 * facetArea S p * w3b_P S p) by dsimp only [m]; ring1,
   mul_div_cancel_left₀ _ J.ne']; ring1
 rw [← mul_add, ← mul_add, ← lintegral_add_left (o ..), ← lintegral_add_left (show Measurable fun u
  => _ + _ from
  (o ..).add (o ..)), setLIntegral_congr_fun (isOpen_stdTriSet false).measurableSet
   fun u ⟨a, b, c⟩ => by
   have q : 0 ≤ 1 - u.1 - u.2 := sub_sub (1 : ℝ) u.1 u.2 ▸ sub_nonneg.mpr c.le
   have h (x y z : ℝ) : 0 ≤ m * w3b_5 (x ^ 2) (y ^ 2) (z ^ 2) u := mul_nonneg l (add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg q a.le)
    (sq_nonneg x)) (mul_nonneg (mul_nonneg a.le b.le) (sq_nonneg y)))
    (mul_nonneg (mul_nonneg b.le q) (sq_nonneg z)))
   rw [← ofReal_add (h ..) (h ..), ← ofReal_add (add_nonneg (h ..) (h ..)) (h ..),
    show m * _ + m * _ + m * _ = m * w3b_P S p * w3b_5 1 1 1 u by
     unfold w3b_P w3b_5; ring1, ofReal_mul A],
  lintegral_const_mul _ (n 1 1 1).ennreal_ofReal, show ∫⁻ u in stdTriSet false, ofReal (w3b_5 1 1 1
   u) = ofReal (1 / 8) by
   simpa only [w3b_5, stdBary, mul_one] using lintegral_stdBary_sym false, D, s] at B
 exact (ENNReal.mul_le_mul_iff_right three_ne_zero ENNReal.ofNat_ne_top).mp B
private lemma w3b_G {n : ℕ} (e : 4 ≤ n) {S} (t : S.card = n) (c : w3b_S S) (b : w3b_B S (1 / 2)) (d
  : w3b_T S) : let A := 3 * polyVolume S / ((2 * n - 4 : ℕ) : ℝ)
  (facetsOf S).card = 2 * n - 4 ∧
  (∑ p ∈ facetsOf S, w3b_A S p = 3 * polyVolume S) ∧ (∑ p ∈ facetsOf S, w3b_A S p * w3b_P S p) /
  24 ≤ volumeDeficit S ∧ fejesTothConstant / (n : ℝ) - 2 * √3 * π * volumeDeficit S / (n - 2)
  + √3 / 6 * (∑ p ∈ facetsOf S, (w3b_A S p - A) ^ 2) + (∑ p ∈ facetsOf S, w3b_A S p * w3b_Q S
  p) / 24 ≤ volumeDeficit S := by
 classical
 intro A; obtain ⟨u, -, -, -, -, l, v, -, w, -⟩ := w3b_k; let F := facetsOf S
 have k := (simplicial_planarTriangulation e t c u b d).2.1
 have f := w3b_v c b; obtain ⟨z, y, r⟩ := w3b_e e S; set D := volumeDeficit S
 choose B a using fun p : {q // q ∈ F} => w3b_C c b d p.2; have i (p) (h : p ∈ F) : 0 ≤ w3b_A S p
  * w3b_P S p / 24 := div_nonneg (mul_nonneg (w3b_a b h) (w3b_0 S p).1) (by norm_num1)
 have x : (∑ p ∈ F, w3b_A S p * w3b_P S p) / 24 ≤ D := w3b_d c (iUnion_subset fun p => (a p).2.1)
  (by rw [Finset.sum_div]; exact sum_nonneg i) <| by
   rw [measure_iUnion₀ (fun p q ne => w3b_j b p.2 q.2 (Subtype.coe_ne_coe.mpr ne) ((a p).2.2.1 q
    q.2) ((a q).2.2.1 p p.2)) fun p => (a p).1.nullMeasurableSet, tsum_fintype, Finset.sum_div,
    ofReal_sum_of_nonneg i, ← F.sum_attach fun _ => ofReal (_ / 24)]
   exact sum_le_sum fun p _ => (a p).2.2.2
 have g : _ ≤ D := (sum_le_sum fun p h => show √3 / 6 * w3b_A S p ^ 2 + w3b_A S p * w3b_Q S p
  / 24 ≤ w3b_A S p * w3b_P S p / 24 by
  have o := mul_le_mul_of_nonneg_left (w3b_H d (w3b_F c b d h)).2.2 (w3b_a b h)
  have m := mul_le_mul_of_nonneg_left (sq (w3b_A S p) ▸ mul_le_mul_of_nonneg_left
   (mul_le_of_le_one_left (w3b_f h).2.2.le (w3b_1 c h)) (w3b_a b h)) l.le
  have e1 : w3b_A S p * (4 * √3 * facetArea S p + w3b_Q S p) =
   4 * (√3 * (w3b_A S p * facetArea S p)) + w3b_A S p * w3b_Q S p := by ring1
  unfold w3b_Q at e1 ⊢; unfold w3b_P; linarith only [o, m, e1]).trans (by rw [← Finset.sum_div]; exact x)
 have j : (0 : ℝ) < n - 2 := by linarith only [z, y]
 rw [sum_add_distrib, ← mul_sum, ← Finset.sum_div, show (∑ p ∈ F, w3b_A S p ^ 2) = ((2 * n - 4 : ℕ) : ℝ)
  * A ^ 2 + ∑ p ∈ F, (w3b_A S p - A) ^ 2 by
   simp only [F, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ←
    mul_sum, f, k]; linear_combination -2 * A * div_mul_cancel₀ (3 * polyVolume S) y.ne',
     mul_add,
  show √3 / 6 * (((2 * n - 4 : ℕ) : ℝ) * A ^ 2) = (fejesTothConstant - 2 * √3 * π * D + 3
   / 4 * √3 * D ^ 2) / (n - 2) by
   dsimp only [A]; rw [z, show 2 * (n : ℝ) - 4 = 2 * (n - 2) by ring1, r, div_pow,
    mul_div_assoc', sq (2 * _), mul_div_mul_left _ _ (mul_ne_zero two_ne_zero j.ne'), w]
   simp only [div_eq_mul_inv, mul_inv]; ring1, add_div, sub_div] at g
 exact ⟨k, f, x, by
  linarith only [g, div_le_div_of_nonneg_left v.le j (sub_le_self _ zero_le_two), div_nonneg
   (mul_nonneg (mul_nonneg (by norm_num1 : (0 : ℝ) ≤ 3 / 4) l.le) (sq_nonneg D)) j.le]⟩
private lemma w3b_x {S p} (k : w3b_S S) (l : w3b_B S (1 / 2)) (j : w3b_T S) (o : p ∈ facetsOf S) {x
  v : S} (ne : x.1 ≠ v.1) (m : inner ℝ x.1 p.1 = p.2) (n : inner ℝ v.1 p.1 = p.2) : (oneSkeleton
  S).Adj x v := by
 have s := (simplicial_edge_iff_posFacet w3b_k.1 l k j).2.1
 have f := w3b_F k l j o; have b := isPosFacet_basic j f
 have g {a c d} (h : IsPosFacet S a c d p) {u w : S} (r : u.1 = a) (q : w.1 = c) : (oneSkeleton
  S).Adj u w := (s _ u.2 _ w.2).mpr ⟨_, p, r ▸ q ▸ h⟩
 rcases (b.2.2.2.2.2.1 x.1 x.2).mp m with e|e|e <;>
  rcases (b.2.2.2.2.2.1 v.1 v.2).mp n with i|i|i <;> first
  | exact (ne (e.trans i.symm)).elim | exact g f e i | exact g b.2.2.2.1 e i
  | exact g b.2.2.2.2.1 e i | exact (g f i e).symm | exact (g b.2.2.2.1 i e).symm
  | exact (g b.2.2.2.2.1 i e).symm
private lemma w3b_V {S} (g : w3b_S S) (L : w3b_B S (1 / 2)) (K : w3b_T S) (x : S) {q : _ × ℝ} {v}
  (N : ∀ y ∈ S.erase x.1, inner ℝ y q.1 ≤ q.2) (I : q.2 < inner ℝ x.1 q.1) (s : v ∈ S.erase x.1)
  (r : inner ℝ v q.1 = q.2) : (oneSkeleton S).Adj x ⟨v, mem_of_mem_erase s⟩ := by
 classical
 set E := S.erase v; have z := mem_of_mem_erase s; have j := ne_of_mem_erase s
 have k := g v z; have i {y} (h : y ∈ E) := sub_pos.mpr (sphere_inner_lt_one (g _
  (mem_of_mem_erase h)) k (ne_of_mem_erase h)).2; have m : x.1 ∈ E := mem_erase.mpr ⟨j.symm, x.2⟩
 obtain ⟨w, o, B⟩ := E.exists_max_image (fun y => inner ℝ (y - v) q.1 / (1 - inner ℝ y v)) ⟨x.1, m⟩
 set M := inner ℝ (w - v) q.1 / (1 - inner ℝ w v)
 have n : inner ℝ (w - v) q.1 = M * (1 - inner ℝ w v) := (div_mul_cancel₀ _ (i o).ne').symm
 have D := (div_pos (by rw [inner_sub_left, r]; exact sub_pos.mpr I) (i m)).trans_le (B _ m)
 obtain rfl : w = x.1 := not_not.mp fun ne => (N w (mem_erase.mpr ⟨ne, mem_of_mem_erase
  o⟩)).not_gt (by rw [inner_sub_left, r] at n; linarith only [n, mul_pos D (i o)])
 set d := q.1 + M • v
 have C (y) : inner ℝ y d - inner ℝ v d = inner ℝ (y - v) q.1 - M * (1 - inner ℝ y v) := by
  simp only [d, inner_add_right, real_inner_smul_right, inner_sub_left, w3b_3 k]; ring1
 have A {y} (f : y ∈ S) : inner ℝ y d ≤ inner ℝ v d := if h : y = v then h ▸ le_rfl else by
  linarith only [C y, (div_le_iff₀ (i (mem_erase.mpr ⟨h, f⟩))).mp (B y (mem_erase.mpr ⟨h, f⟩))]
 have O : inner ℝ x.1 d = inner ℝ v d := sub_eq_zero.mp ((C x.1).trans (sub_eq_zero.mpr n))
 by_cases F : ∃ c ∈ S, c ≠ x.1 ∧ c ≠ v ∧ inner ℝ c d = inner ℝ v d
 · obtain ⟨c, l, G, H, P⟩ := F
   have J : d ≠ 0 := fun e => (mul_pos D (i (mem_erase.mpr ⟨H, l⟩))).not_ge (by
    have h := r ▸ N c (mem_erase.mpr ⟨G, l⟩); simp only [eq_neg_of_add_eq_zero_left e,
     inner_neg_right, real_inner_smul_right, w3b_3 k] at h; linarith only [h])
   set u := ‖d‖⁻¹ • d; have t {y} (e : inner ℝ y d = inner ℝ v d) : inner ℝ y u = inner ℝ v u := by
    simp only [u, real_inner_smul_right, e]
   exact w3b_x g L K (p := (u, inner ℝ v u)) (mem_facetsOf_iff.mpr ⟨by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr J)], fun y f => by
     simpa only [u, real_inner_smul_right] using mul_le_mul_of_nonneg_left (A f) (inv_nonneg.mpr
      (norm_nonneg d)), v, z, x.1, x.2, c, l, rfl, t O, t P,
    sphere_three_not_collinear k (g x.1 x.2) (g c l) j H.symm G.symm⟩) j.symm (t O) rfl
 · exact ⟨j.symm, d, _, (real_inner_comm ..).trans O, real_inner_comm .., fun y f a b =>
    (real_inner_comm ..).trans_lt ((A f).lt_of_ne fun e => F ⟨y, f, a, b, e⟩)⟩
private lemma w3b_E {S x} (T : 4 ≤ S.card) (j : w3b_S S) (I : w3b_B S (9 / 10)) (N : x ∈ S) : ∃ o
  r, 0 < r ∧ ball o r ⊆ convexHull ℝ (SetLike.coe (S.erase x)) := by
 classical
 obtain ⟨t, k, M⟩ := (S.erase x).exists_subset_card_eq (card_erase_of_mem N ▸ Nat.le_sub_one_of_lt
  T); obtain ⟨a, b, c, X, W, V, rfl⟩ := card_eq_three.mp M
 have E := k (mem_insert_self ..); have D := k (mem_insert_of_mem (mem_insert_self ..))
 have C := k (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c)))
 by_cases H : ∃ y ∈ S.erase x, tripleProduct (b - a) (c - a) (y - a) ≠ 0
 · obtain ⟨y, i, L⟩ := H; obtain ⟨o, r, P, Q⟩ := ball_subset_tetrahedron L
   exact ⟨o, r, P, Q.trans (convexHull_mono (by
    rintro z (rfl|rfl|rfl|rfl); exacts [E, D, C, i]))⟩
 exfalso; set n := crossVec (b - a) (c - a); set w := ‖n‖⁻¹ • n
 have B : ‖w‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr
  (sphere_three_not_collinear (j _ (mem_of_mem_erase E)) (j _ (mem_of_mem_erase D)) (j _
   (mem_of_mem_erase C)) X W V))]
 have A (y) (i : y ∈ S.erase x) : inner ℝ y w = inner ℝ a w := sub_eq_zero.mp <| by
  have e := not_not.mp fun h => H ⟨y, i, h⟩; rw [(tripleProduct_cyclic ..).1, ←
   (crossVec_props ..).2.2.1] at e; rw [← inner_sub_left, real_inner_smul_right, e, mul_zero]
 obtain ⟨u, d, F, s, U⟩ : ∃ u d, ‖u‖ = 1 ∧ (∀ y ∈ S.erase x, inner ℝ y u = d) ∧ d ≤ inner ℝ x u :=
  (le_total (inner ℝ a w) (inner ℝ x w)).elim (⟨w, _, B, A, ·⟩) fun h => ⟨-w, _, norm_neg w ▸ B,
   fun y i => by rw [inner_neg_right, A y i], by rw [inner_neg_right]; exact neg_le_neg h⟩; have R
    := w3b_t I (r := 4 / 5) (by norm_num1) (by
  norm_num1) (norm_neg u ▸ F) (c := -d) fun y i => by
   rw [inner_neg_right]; exact neg_le_neg (if e : y = x then e ▸ U else
   (s y (mem_erase.mpr ⟨e, i⟩)).ge)
 obtain ⟨f, l⟩ := exists_unit_perp u F; have G : ‖f‖ = 1 := l.1 0
 have p {y} (i : y ∈ S) (e : y ≠ x) : |inner ℝ y f| ≤ 3 / 5 := by
  have q := (onb_lin l (inner ℝ y f) (inner ℝ y (crossVec u f)) (inner ℝ y u)).2.2.2; rw [←
   onb_expand l y] at q
  rw [j y i, s y (mem_erase.mpr ⟨e, i⟩)] at q; rw [← abs_of_pos (by norm_num1 : (0 : ℝ) < 3 / 5),
   ← sq_le_sq]; linarith only [q, sq_nonneg (inner ℝ y (crossVec u f)), pow_le_pow_left₀ (by
   norm_num1 : (0 : ℝ) ≤ 4 / 5) R 2]
 have g {v} (O : ‖v‖ = 1) (K : inner ℝ x v ≤ 0) (J : ∀ y ∈ S, y ≠ x → inner ℝ y v ≤ 3 / 5) :=
  (w3b_t I (r := 4 / 5) (by norm_num1) (by norm_num1) O fun y i => if e : y = x then (e ▸
  K).trans (by norm_num1) else J y i e).not_gt (by norm_num1)
 exact (le_total 0 (inner ℝ x f)).elim (fun h => g (norm_neg f ▸ G)
  (by rw [inner_neg_right]; exact neg_nonpos.mpr h) fun y m e =>
  by rw [inner_neg_right]; exact (neg_le_abs _).trans (p m e))
  fun h => g G h fun _ m e => (le_abs_self _).trans (p m e)
private lemma w3b_L {S x y} (T : 4 ≤ S.card) (c : w3b_S S) (C : w3b_B S (9 / 10)) (p : w3b_T S)
  (b : x ∈ S) (D : y ∈ S.erase x) {M R : ℝ} (E : 0 ≤ M) (F : M ≤ 3 / 5) (z : 0 < R)
  (w : R ≤ 1) (cv : ∀ u, ‖u‖ = 1 → ∃ v ∈ S, ‖u - v‖ ≤ M - ‖x - y‖)
  (t : ∀ v : S, (oneSkeleton S).Adj ⟨x, b⟩ v → ‖v.1 - x‖ ≤ R) :
  w3b_B (S.erase x) (1 - M ^ 2 / 2) ∧ polyVolume S - polyVolume (S.erase x) ≤
   5 * R ^ 2 * (‖x - y‖ * (‖x - y‖ / 2 + M)) := by
 classical
 set A := S.erase x; have G : w3b_S A := fun v h => c v (mem_of_mem_erase h)
 set d := ‖x - y‖; have a := norm_nonneg (x - y); have I := c x b; have J := G y D
 have r : w3b_B S (1 / 2) := (ball_subset_ball (by norm_num1)).trans C
 have K (q) (l : q ∈ facetsOf A) : 1 - M ^ 2 / 2 ≤ q.2 := by
  obtain ⟨k, su, -⟩ := w3b_f l; obtain ⟨v, P, Q⟩ := cv q.1 k
  obtain ⟨u, U, V⟩ : ∃ u ∈ A, ‖u - q.1‖ ≤ M := if e : v = x then ⟨y, D, norm_sub_rev q.1 y ▸
   (norm_sub_le_norm_sub_add_norm_sub q.1 x y).trans ((add_le_add_left (e ▸ Q) _).trans_eq
    (sub_add_cancel M d))⟩
   else ⟨v, mem_erase.mpr ⟨e, P⟩, norm_sub_rev q.1 v ▸ Q.trans (sub_le_self M a)⟩
  exact (w3b_c (G u U) k V).trans (su u U)
 obtain ⟨_, _, L, N⟩ := w3b_E T c C b; have O := w3b_s L N K
 have j : 41 / 50 ≤ 1 - M ^ 2 / 2 := by linarith only [pow_le_pow_left₀ E F 2]
 have e : (0 : ℝ) < 41 / 50 := by norm_num1
 have f := (ball_subset_ball j).trans O
 have k := polyVolume_insert_beyond_beneath e f x; rw [insert_erase b] at k
 set g := (facetsOf A).filter fun q => q.2 < inner ℝ x q.1
 set H := d * (d / 2 + M); have B := mul_nonneg a (add_nonneg (div_nonneg a zero_le_two) E)
 have o (q) (l : q ∈ facetsOf A) (h : q.2 < inner ℝ x q.1) : inner ℝ x q.1 - q.2 ≤ H := by
  have k := (w3b_f l).1; have i : ‖q.1 - x‖ ≤ M := le_of_sq_le_sq (by
   rw [norm_sub_rev]; linarith only [K q l, h, w3b_p I k]) E
  have n : inner ℝ x q.1 - q.2 ≤ inner ℝ (x - y) x + inner ℝ (x - y) (q.1 - x) := by
   rw [← inner_add_right, add_sub_cancel, inner_sub_left]
   exact sub_le_sub_left ((w3b_f l).2.1 y D) _
  rw [inner_sub_left, w3b_3 I, w3b_p J I, norm_sub_rev y x] at n
  rw [show H = d ^ 2 / 2 + d * M by dsimp only [H]; ring1]
  linarith only [n, (real_inner_le_norm (x - y) (q.1 - x)).trans
   (mul_le_mul_of_nonneg_left i a)]
 have u := (mul_sum g (facetArea A) (41 / 50)).trans_le <| (sum_le_sum fun q m => by
  have l := (mem_filter.mp m).1; have s := ball_inner_le_of_supp e f (w3b_f l).1 (w3b_f l).2.1
  rw [inner_zero_left, zero_add] at s
  exact mul_le_mul_of_nonneg_right s (w3b_f l).2.2.le).trans <| w3b_q G
  ((ball_subset_ball (by norm_num1 : (1 / 2 : ℝ) ≤ 41 / 50)).trans f) (filter_subset ..) I z w
   fun q m v i n =>
  t ⟨v, mem_of_mem_erase i⟩ (w3b_V c r p ⟨x, b⟩ (w3b_f (mem_filter.mp m).1).2.1
   (mem_filter.mp m).2 i n)
 exact ⟨O, sub_le_iff_le_add'.mpr <| k.trans_le <| add_le_add_right ((mul_le_mul_of_nonneg_left
  (((sum_le_sum fun q m =>
  mul_le_mul_of_nonneg_left (o q (mem_filter.mp m).1 (mem_filter.mp m).2)
  (w3b_f (mem_filter.mp m).1).2.2.le).trans_eq (sum_mul ..).symm).trans
  (mul_le_mul_of_nonneg_right ((le_div_iff₀' e).mpr u) B)) (by norm_num1 : (0 : ℝ) ≤ 1 / 3)).trans
  (by
   rw [← mul_assoc]
   exact mul_le_mul_of_nonneg_right (by
    linarith only [sq_nonneg R] : 1 / 3 * (12 * R ^ 2 / (41 / 50)) ≤ 5 * R ^ 2) B)) _⟩
private lemma w3b_K {n : ℕ} (F : 4 ≤ n) (o : (10 ^ 8 : ℝ) ≤ n) {S x} (J : IsMaxVolumeInscribed n
  S) (Y : w3b_B S (9 / 10)) (V : w3b_T S) (l : x ∈ S) (Q : ∀ v : S, (oneSkeleton S).Adj ⟨x, l⟩ v
  → ‖v.1 - x‖ ≤ 25 / √n) (q) (w : ‖q‖ = 1) : ∃ y ∈ S, ‖q - y‖ ≤ 250 / √n := by
 classical
 obtain ⟨H, -, P⟩ := w3b_n F; have t := J.1.2; set L := 25 / √n
 have D : 0 < L := div_pos (by norm_num1) P; have ne : S.Nonempty := ⟨x, l⟩
 have X : w3b_B S (1 / 2) := (ball_subset_ball (by norm_num1)).trans Y; set A := S.erase x
 obtain ⟨p, I, K⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ _) 1).exists_isMaxOn ⟨x,
  mem_sphere_zero_iff_norm.mpr (t x l)⟩ (Continuous.finset_inf'_apply ne fun _ _ =>
   (continuous_id.sub
  continuous_const).norm).continuousOn
 have C := mem_sphere_zero_iff_norm.mp I; set j := S.inf' ne fun y => ‖p - y‖
 have O {u} (G : ‖u‖ = 1) : ∃ y ∈ S, ‖u - y‖ ≤ j := by
  obtain ⟨y, E, yu⟩ := exists_mem_eq_inf' ne fun z => ‖u - z‖
  exact ⟨y, E, yu.symm ▸ K (mem_sphere_zero_iff_norm.mpr G)⟩
 by_cases R : j ≤ 250 / √n; · obtain ⟨y, E, qy⟩ := O w; exact ⟨y, E, qy.trans R⟩
 exfalso; replace R : 10 * L < j := (by dsimp only [L]; ring1 : 10 * L = _).trans_lt
  (lt_of_not_ge R); have k := (mul_pos (by norm_num1) D).trans R; have B := sq_pos_of_pos k
 have N {y} (T : y ∈ S) : inner ℝ y p ≤ 1 - j ^ 2 / 2 := by
  rw [w3b_p (t y T) C, norm_sub_rev]
  linarith only [pow_le_pow_left₀ k.le (S.inf'_le (f := fun z => ‖p - z‖) T) 2]
 have U : j ^ 2 ≤ 1 / 4 := by
  linarith only [w3b_t Y (r := 7 / 8) (by norm_num1) (by norm_num1) C fun _ => N]
 obtain ⟨v, Z⟩ := card_pos.mp ((by norm_num1 : 0 < 3).trans_le (vertexDegree_eq_card_filter
  (oneSkeleton S) ⟨x, l⟩ ▸ three_le_vertexDegree_of_isThreeConnected
  (simplicial_planarTriangulation F J.1.1 t w3b_k.1 X V).1.1 ⟨x, l⟩))
 have av := (mem_filter.mp Z).2; have xv := norm_sub_rev v.1 x ▸ Q v av
 have j2 : j ≤ 1 / 2 := le_of_sq_le_sq (U.trans_eq (by norm_num1)) w3b_k.1.le
 obtain ⟨bA, ls0⟩ := w3b_L (J.1.1 ▸ F) t Y V l (mem_erase.mpr ⟨fun h => av.ne
  (Subtype.ext h.symm), v.2⟩) (M := 11 / 10 * j) (mul_nonneg (by norm_num1) k.le)
  (by linarith only [j2]) D ((div_le_one P).mpr (le_of_sq_le_sq (by
   rw [sq_sqrt H.le]; linarith only [o]) P.le)) (fun u G => let ⟨y, E, yu⟩ := O G
   ⟨y, E, by linarith only [yu, xv, R]⟩) Q
 have lr : 0 ≤ ‖x - v.1‖ := norm_nonneg _
 have ls : polyVolume S - polyVolume A ≤ 23 / 4 * (L ^ 3 * j) := ls0.trans
  ((mul_le_mul_of_nonneg_left (mul_le_mul xv (by linarith only [xv, R] : _ ≤ 23 / 20 * j)
  (add_nonneg (div_nonneg lr zero_le_two) (mul_nonneg (by norm_num1) k.le)) D.le) (mul_nonneg (by
   norm_num1) (sq_nonneg L))).trans_eq (by ring1))
 obtain ⟨e, W⟩ := exists_unit_perp p C; set d := crossVec p e; set c := 1 - 3 / 8 * j ^ 2
 have ip := w3b_3 C; set s := 9 / 40 * j; let g (a b : ℝ) := a • e + b • d + c • p
 have pT := subset_convexHull ℝ (SetLike.coe (insert p A)) (mem_insert_self p A)
 have mk (a b : ℝ) (h : a ^ 2 + b ^ 2 ≤ s ^ 2) : g a b ∈ convexHull ℝ (SetLike.coe (insert p A)) ∧
  c ≤ inner ℝ (g a b) p := ⟨(show (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • ((2 * a) • e + (2 * b) • d + (1
  - 3 / 4 * j ^ 2) • p) = g a b by
   ext i; simp only [g, c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring1) ▸
    convex_convexHull ℝ _ pT (convexHull_mono (coe_subset.mpr (subset_insert p A)) (bA
    (mem_ball_zero_iff.mpr (lt_of_pow_lt_pow_left₀ 2 (by rw [mul_pow]; linarith only [U])
     ((onb_lin W (2 * a)
    (2 * b) (1 - 3 / 4 * j ^ 2)).2.2.2.trans_lt (by
      dsimp only [s] at h
      rw [mul_pow]; linarith only [h, B, mul_le_mul_of_nonneg_left U B.le])))))) w3b_k.1.le
       w3b_k.1.le
    (add_halves 1), ((onb_lin W a b c).2.2.1).ge⟩
 have hK := convexHull_min (s := {g s 0, g (-s) 0, p, g 0 s}) (by
  have z (a b : ℝ) (h : a ^ 2 + b ^ 2 = s ^ 2) := mk a b h.le; rintro _ (rfl|rfl|rfl|rfl)
  exacts [z _ _ (by ring1), z _ _ (by ring1), ⟨pT, by change 1 - 3 / 8 * j ^ 2 ≤ _; linarith only
   [ip, B]⟩, z _ _
   (by ring1)])
  ((convex_convexHull ℝ _).inter (convex_halfSpace_ge (w3b_l p) c))
 have j4 := pow_pos k 4; have gn := w3b_g F J l C (fun m => (ip ▸ N (mem_of_mem_erase m)).not_gt
  (sub_lt_self 1 (half_pos B))) (v := 81 / 12800 * j ^ 4)
  (mul_nonneg (by norm_num1) j4.le) (le_of_eq <| by
  rw [volume_tetrahedron, show tripleProduct (g (-s) 0 - g s 0) (p - g s 0) (g 0 s - g s 0) =
   2 * s ^ 2 * (1 - c) * tripleProduct e d p by
   simp only [g, tripleProduct, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
   ring1, (crossVec_onb_eq W).2.2, mul_one,
   show 2 * s ^ 2 * (1 - c) = 243 / 6400 * j ^ 4 by dsimp only [s, c]; ring1,
   abs_of_pos (mul_pos (by norm_num1) j4)]; exact congrArg ofReal (by ring1)) fun u G =>
  ⟨(hK G).1, fun uA => (inner_le_hull (fun _ h => N (mem_of_mem_erase h)) uA).not_gt ((by
   dsimp only [c]; linarith only [B] : 1 - j ^ 2 / 2 < c).trans_le (hK G).2)⟩
 have h3 := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ R (mul_nonneg (by norm_num1) D.le)
  (by norm_num1 : 3 ≠ 0)) k
 rw [mul_pow, show (10 : ℝ) ^ 3 = 1000 by norm_num1, mul_assoc,
  show j ^ 3 * j = j ^ 4 by ring1] at h3
 linarith only [h3, gn.trans ls, mul_pos (pow_pos D 3) k]
private lemma w3b_M {n : ℕ} (D : 4 ≤ n) (O : (10 ^ 8 : ℝ) ≤ n) {S x y} (Q : IsMaxVolumeInscribed n
  S) (l : volumeDeficit S ≤ 1 / 10 ^ 6) (o : w3b_B S (9 / 10)) (E : w3b_T S) (r : (facetsOf
  S).card = 2 * n - 4) (Z : ∑ p ∈ facetsOf S, w3b_A S p = 3 * polyVolume S) (H : ∀ q, ‖q‖ = 1 →
  ∃ z ∈ S, ‖q - z‖ ≤ 250 / √n) (X : ∀ u v : S, (oneSkeleton S).Adj u v → ‖u.1 - v.1‖ ≤ 500 /
  √n) (B : x ∈ S) (W : y ∈ S) (xy : x ≠ y) : 1 / 10 ^ 10 / √n ≤ ‖x - y‖ := by
 classical
 obtain ⟨i, -, j⟩ := w3b_n D; set J := ‖x - y‖; have T := norm_nonneg (x - y); set q := √n
 by_cases I : 1 / q ≤ J; · exact (div_le_div_of_nonneg_right (by norm_num1) j.le).trans I
 replace I := lt_of_not_ge I; have d := Q.1.2; set A := S.erase x; have Y := d x B
 have G : w3b_B S (1 / 2) := (ball_subset_ball (by norm_num1)).trans o
 have L := sq_sqrt i.le; have q4 : 10 ^ 4 ≤ q := le_of_sq_le_sq (by linarith only [L, O]) j.le
 have U : 0 < 500 / q := div_pos (by norm_num1) j
 have R1 : 500 / q ≤ 1 := (div_le_one j).mpr ((by norm_num1 : (500 : ℝ) ≤ 10 ^ 4).trans q4)
 have ls := ((w3b_L (Q.1.1 ▸ D) d o E B (mem_erase.mpr ⟨xy.symm, W⟩) (M := 251 / q)
  (div_nonneg (by norm_num1) j.le) ((div_le_iff₀ j).mpr (by linarith only [q4])) U R1
  (fun u G => let ⟨w, hw, s⟩ := H u G; ⟨w, hw, by
   linarith only [s, I, add_div (250 : ℝ) 1 q]⟩)
  fun v a => norm_sub_rev x v.1 ▸ X ⟨x, B⟩ v a).2.trans (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left (by
   linarith only [I, one_div_pos.mpr j, add_div (1 : ℝ) 251 q] : J / 2 + 251 / q ≤ 252 / q) T)
  (mul_nonneg (by norm_num1) (sq_nonneg _)))).trans_eq
  (by rw [div_pow, L]; ring1 : _ = 315 * 10 ^ 6 * J / (n * q))
 let M := (facetsOf S).filter fun p => inner ℝ x p.1 = p.2; have st : ∑ p ∈ M, w3b_A S p ≤ 3 * 10
  ^ 6 / n := (w3b_q d G (filter_subset ..) Y U R1 fun p F v hv vp => if e : v = x then by
   rw [e, sub_self, norm_zero]; exact U.le else
   norm_sub_rev x v ▸ X ⟨x, B⟩ ⟨v, hv⟩ (w3b_x d G E (mem_filter.mp F).1 (Ne.symm e)
    (mem_filter.mp F).2 vp)).trans_eq (by rw [div_pow, L]; ring1)
 obtain ⟨p, pd, pA⟩ : ∃ p ∈ facetsOf S \ M, 4 / (n : ℝ) ≤ w3b_A S p := not_not.mp fun no => by
  have le : ∑ p ∈ facetsOf S \ M, w3b_A S p ≤ 8 := (sum_le_sum fun p h => le_of_not_gt fun g =>
   no ⟨p, h, g.le⟩).trans (by rw [sum_const, nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (by rw [r, (w3b_e D S).1]; linarith
     only [] : _ ≤ 2 * (n : ℝ))) (div_nonneg (by norm_num1) i.le)).trans_eq (by
      rw [mul_assoc, mul_comm (n : ℝ), div_mul_cancel₀ _ i.ne']; norm_num1))
  rw [← sum_sdiff (filter_subset (fun p => inner ℝ x p.1 = p.2) _), (w3b_e D S).2.2] at Z;
   linarith only [Z, st, le, l,
   pi_bounds_d4.1, (div_le_one i).mpr ((by norm_num1 : (3 * 10 ^ 6 : ℝ) ≤ 10 ^ 8).trans O)]
 have C := (mem_sdiff.mp pd).1; obtain ⟨k, s1, V⟩ := w3b_f C; have f := w3b_F d G E C
 have A1 : 4 / (n : ℝ) ≤ facetArea S p := pA.trans (mul_le_of_le_one_left V.le (w3b_1 d C))
 have bf := isPosFacet_basic E f; have R {a b c} (g : IsPosFacet S a b c p) := w3b_r (d b g.2.2.1)
  (d a g.2.1) k g.2.2.2.2.2.1 g.2.2.2.2.1 (w3b_h G C).2.le; have F : 1 / (n : ℝ) ≤ 1 - p.2 := by
  have q0 := (w3b_0 S p).2; unfold w3b_Q at q0; dsimp only at q0
  have sA := mul_le_mul w3b_k.2.2.2.1 A1 (div_nonneg (by norm_num1) i.le) w3b_k.2.2.2.2.2.1.le
  linarith only [(w3b_H E f).2.2, q0, sA, show 4 * √3 * facetArea S p = 4 * (√3 * facetArea S p)
   by ring1, show (173 / 100 : ℝ) * (4 / n) = 173 / 25 * (1 / n) by ring1,
   one_div_nonneg.mpr i.le, R f, R bf.2.2.2.1, R bf.2.2.2.2.1]
 have P := w3b_3 k; have N : 0 < 1 - p.2 := (one_div_pos.mpr i).trans_le F
 have gn := w3b_g D Q B k (fun h => (P ▸ s1 p.1 (mem_of_mem_erase h)).not_gt (sub_pos.mp N))
  (v := 4 / 3 / n ^ 2) (div_nonneg (by norm_num1) (sq_nonneg _)) ((ofReal_le_ofReal (by
   rw [P, abs_of_pos N, show 4 / 3 / (n : ℝ) ^ 2 = 1 / 3 * (4 / n * (1 / n)) by ring1, mul_assoc]
   exact mul_le_mul_of_nonneg_left (mul_le_mul A1 F (one_div_nonneg.mpr i.le) V.le) (by
    norm_num1))).trans_eq ((facetArea_pos_and_pyramid C p.1).2.2).symm)
  fun _ ⟨t, ⟨t0, t1⟩, z, zf, e⟩ => ⟨e ▸ convex_convexHull ℝ _ (subset_convexHull ℝ _
   (mem_insert_self ..)) (convexHull_mono (fun v h => mem_insert_of_mem (mem_erase.mpr ⟨fun vx
   => (Finset.mem_sdiff.mp pd).2 (mem_filter.mpr ⟨C, by rw [← vx]; exact (mem_filter.mp h).2⟩),
   (mem_filter.mp h).1⟩)) zf) (sub_nonneg.mpr t1.le) t0.le (sub_add_cancel 1 t), fun K =>
   (inner_le_hull (fun w h => s1 w (mem_of_mem_erase h)) K).not_gt (by
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, P, convexHull_min (t :=
     {v | inner ℝ v p.1 = p.2}) (fun _ h => (mem_filter.mp h).2) (convex_hyperplane (w3b_l
     p.1) p.2) zf]; linarith only [mul_pos (sub_pos.mpr t1) N])⟩
 have m := (div_le_div_iff₀ (sq_pos_of_pos i) (mul_pos i j)).mp (gn.trans ls)
 rw [show (n : ℝ) ^ 2 = q * (n * q) by rw [sq, mul_left_comm, mul_self_sqrt i.le], ← mul_assoc _
  q] at m; exact (div_le_iff₀ j).mpr (by
  linarith only [le_of_mul_le_mul_right m (mul_pos i j), mul_nonneg T j.le])
private lemma w3b_R {a b c A h B s : ℝ} (f : 0 ≤ a) (i : a ≤ 500) (F : 0 ≤ b) (w : b ≤ 500) (D : 0
  ≤ c) (t : c ≤ 500) (j : 0 ≤ A) (q : 1 / 2 ≤ h) (U : h ≤ 1) (Z : 6 ≤ B) (Y : B ≤ 7) (e : 3 ≤ s)
  (T : 3 * s ^ 4 = 64 * π ^ 2) (S : 16 * A ^ 2 = 2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^
  2) - a ^ 4 - b ^ 4 - c ^ 4) : (a / s - 1) ^ 2 ≤ 10 ^ 5 * ((h * A - B) ^ 2 + (B - 2 * π) ^ 2 +
  (1 - h) ^ 2) + 10 ^ 15 * (h * A * ((a - b) ^ 2 + (c - a) ^ 2)) := by
 have g := w3b_k.2.1.trans_le e; have k := sub_nonneg.mpr U
 have m := add_nonneg (sq_nonneg (a - b)) (sq_nonneg (c - a))
 by_cases p : |h * A - B| < 3
 · obtain ⟨Q, P⟩ := abs_lt.mp p
   have A3 : 3 ≤ h * A := by linarith only [Q, Z]
   have H : A ≤ 20 := by linarith only [P, Y, mul_le_mul_of_nonneg_right q j]
   have G := pow_le_pow_left₀ f i 2; have X := pow_le_pow_left₀ F w 2
   have C := pow_le_pow_left₀ D t 2; have E {d u v : ℝ} (R : 0 ≤ u) (K : u ≤ 1000) (l : -750000 ≤
    v) (r : v ≤ 750000) : |d * (u * v)| ≤ 10 ^ 9 * |d| := by
    rw [abs_mul, abs_mul, abs_of_nonneg R, mul_comm]; exact mul_le_mul_of_nonneg_right
     ((mul_le_mul K (abs_le.mpr ⟨l, r⟩) (abs_nonneg _) (by norm_num1)).trans (by norm_num1))
     (abs_nonneg d)
   have W : |16 * A ^ 2 - 3 * a ^ 4| ≤ 10 ^ 9 * (|a - b| + |c - a|) := by
    rw [show 16 * A ^ 2 - 3 * a ^ 4 = (b - a) * ((b + a) * (a ^ 2 + 2 * c ^ 2 - b ^ 2)) + (c - a)
     * ((c + a) * (3 * a ^ 2 - c ^ 2)) by rw [S]; ring1, mul_add, abs_sub_comm a b]
    exact (abs_add_le ..).trans (add_le_add (E (add_nonneg F f) ((add_le_add w i).trans_eq (by
     norm_num1))
     (by linarith only [X, sq_nonneg a, sq_nonneg c]) (by linarith only [G, C, sq_nonneg b]))
     (E (add_nonneg D f) ((add_le_add t i).trans_eq (by norm_num1))
     (by linarith only [C, sq_nonneg a])
     (by linarith only [G, sq_nonneg c])))
   have n := mul_le_mul e (le_add_of_nonneg_of_le f e) w3b_k.2.1.le g.le
   have o : 243 ≤ 3 * (s * (a + s) * (a ^ 2 + s ^ 2)) := by
    have L : 9 ≤ a ^ 2 + s ^ 2 := by
     linarith only [sq_nonneg a, pow_le_pow_left₀ w3b_k.2.1.le e 2]
    linarith only [mul_le_mul n L (by norm_num1) (by linarith only [n])]
   have V : |16 * (A + 2 * π) * (A - 2 * π)| ≤ 450 * (20 * (1 - h) + |h * A - 2 * π|) := by
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num1) (add_pos_of_nonneg_of_pos j (mul_pos two_pos
     pi_pos))), show A - 2 * π = (1 - h) * A + (h * A
     - 2 * π) by ring1]; exact mul_le_mul (by linarith only [H, pi_bounds_d4.2])
     ((abs_add_le ..).trans (add_le_add_left ((abs_of_nonneg (mul_nonneg k j)).trans_le (mul_comm
      (1 - h) 20 ▸ mul_le_mul_of_nonneg_left H k)) _)) (abs_nonneg _) (by norm_num1)
   have M := ((mul_le_mul_of_nonneg_right o (abs_nonneg (a / s - 1))).trans_eq (by
    rw [← abs_of_pos ((by norm_num1 : (0 : ℝ) < 243).trans_le o), ← abs_mul,
     show 3 * (s * (a + s) * (a ^ 2 + s ^ 2)) * (a / s - 1) = -(16 * A ^ 2 - 3 * a ^ 4) + 16 *
     (A + 2 * π) * (A - 2 * π) by
      rw [div_eq_mul_inv]; linear_combination 3 * a * (a + s) * (a ^ 2 + s ^ 2) *
       mul_inv_cancel₀ g.ne' - T])).trans
    ((abs_add_le ..).trans ((abs_neg (16 * A ^ 2 - 3 * a ^ 4)).symm ▸ add_le_add W V))
   set x := 10 ^ 7 * (|a - b| + |c - a|); set y := 40 * (1 - h); set z := 2 * |h * A - 2 * π|
   have N := (sq_abs (a / s - 1) ▸ pow_le_pow_left₀ (abs_nonneg _) (by
    linarith only [M, abs_nonneg (a - b), abs_nonneg (c - a), k, abs_nonneg (h * A - 2 * π)] : _
     ≤ x + y + z) 2).trans (by
    linarith only [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)] : _ ≤ 3 * (x ^ 2 + y
     ^ 2 + z ^ 2))
   have J : x ^ 2 ≤ 2 * 10 ^ 14 * ((a - b) ^ 2 + (c - a) ^ 2) := by
    dsimp only [x]; rw [mul_pow]; linarith only [sq_nonneg (|a - b| - |c - a|), sq_abs (a - b),
     sq_abs (c - a)]
   have I : z ^ 2 ≤ 8 * ((h * A - B) ^ 2 + (B - 2 * π) ^ 2) := by
    simp only [z, mul_pow, sq_abs]; linarith only [sq_nonneg (h * A - B - (B - 2 * π))]
   linarith only [N, J, I, show y ^ 2 = 1600 * (1 - h) ^ 2 by ring1, sq_nonneg (1 - h), sq_nonneg
    (h * A - B), sq_nonneg (B - 2 * π), m, mul_le_mul_of_nonneg_right A3 m]
 · have O : (a / s - 1) ^ 2 ≤ 167 ^ 2 := by
    rw [sq_le_sq, abs_of_pos (by norm_num1 : (0 : ℝ) < 167)]; exact abs_le.mpr ⟨by
     linarith only [div_nonneg f g.le],
     by linarith only [(div_le_iff₀ g).mpr (by linarith only [i, e] : a ≤ 167 * s)]⟩
   linarith only [O, sq_abs (h * A - B) ▸ pow_le_pow_left₀ w3b_k.2.1.le (not_lt.mp p) 2,
    mul_nonneg (mul_nonneg (w3b_k.1.le.trans q) j) m, sq_nonneg (B - 2 * π), sq_nonneg (1 - h)]
open Classical in
private lemma w3b_N {S} (r : w3b_S S) (s : w3b_B S (1 / 2)) (o : w3b_T S) (g : ℝ → ℝ) : (∑ u : S, ∑
  v ∈ univ.filter (fun v : S => (oneSkeleton S).Adj u v), g ‖u.1 - v.1‖) = ∑ p ∈ facetsOf S, (g
  ‖(w3b_w S p).2.1 - (w3b_w S p).1‖ + g ‖(w3b_w S p).2.2 - (w3b_w S p).2.1‖ + g ‖(w3b_w S p).1 -
  (w3b_w S p).2.2‖) := by
 have x := simplicial_edge_iff_posFacet w3b_k.1 s r o
 let l p : Fin 3 → _ := ![(w3b_w S p).1, (w3b_w S p).2.1, (w3b_w S p).2.2]
 have t {p} (A : p ∈ facetsOf S) (k : Fin 3) : ∃ z, IsPosFacet S (l p k) (l p (k + 1)) z p := by
  have f := w3b_F r s o A; have b := isPosFacet_basic o f
  fin_cases k; exacts [⟨_, f⟩, ⟨_, b.2.2.2.1⟩, ⟨_, b.2.2.2.2.1⟩]
 trans ∑ e ∈ (S ×ˢ S).filter fun e => IsExposedEdge S e.1 e.2, g ‖e.1 - e.2‖
 · simp only [sum_filter, sum_product]; exact (sum_congr rfl fun u _ => S.sum_attach _).trans
    (S.sum_attach fun u => ∑ v ∈ S, if IsExposedEdge S u v then g ‖u - v‖ else 0)
 symm; trans ∑ a ∈ facetsOf S ×ˢ (univ : Finset (Fin 3)), g ‖l a.1 a.2 - l a.1 (a.2 + 1)‖
 · rw [sum_product]; exact sum_congr rfl fun p _ => by
    simp only [l, Fin.sum_univ_three, Fin.isValue, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
     show (2 : Fin 3) + 1 = 0 from rfl, cons_val_zero, cons_val_one, vec3_two]
    rw [norm_sub_rev (w3b_w S p).1, norm_sub_rev (w3b_w S p).2.1, norm_sub_rev (w3b_w S p).2.2,
     add_assoc]
 have c (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases k with ⟨_ | _ | _ | _, h⟩
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by omega]
 refine sum_nbij (fun a => (l a.1 a.2, l a.1 (a.2 + 1))) ?_ ?_ (fun ⟨u, v⟩ h => ?_) fun _ _ => rfl
 · rintro ⟨p, k⟩ h; obtain ⟨z, m⟩ := t (mem_product.mp h).1 k
   exact mem_filter.mpr ⟨mem_product.mpr ⟨m.2.1, m.2.2.1⟩, (x.2.1 _ m.2.1 _ m.2.2.1).mpr ⟨z, p, m⟩⟩
 · rintro ⟨p, i⟩ d ⟨q, j⟩ w e; have n : l p i = l q j := congrArg Prod.fst e
   have C : l p (i + 1) = l q (j + 1) := congrArg Prod.snd e
   obtain ⟨z, m⟩ := t (mem_product.mp d).1 i; dsimp only at m; rw [n, C] at m
   obtain rfl := (x.1 m (t (mem_product.mp w).1 j).choose_spec).1
   have b := isPosFacet_basic o (w3b_F r s o (mem_product.mp d).1); refine Prod.ext rfl ?_
   rcases c i with rfl | rfl | rfl <;> rcases c j with rfl | rfl | rfl
   exacts [rfl, (b.1 n).elim, (b.2.2.1 n.symm).elim, (b.1 n.symm).elim, rfl, (b.2.1 n).elim,
    (b.2.2.1 n).elim, (b.2.1 n.symm).elim, rfl]
 · obtain ⟨y, B⟩ := mem_filter.mp h; obtain ⟨_, p, f⟩ := (x.2.1 _ (mem_product.mp y).1 _
    (mem_product.mp y).2).mp B; have k i e := (⟨(p, i), mem_product.mpr ⟨f.1, mem_univ _⟩,
    Eq.symm e⟩ : ∃ a ∈ _, (l a.1 a.2, l a.1 (a.2 + 1)) = (u, v))
   exact (w3b_Y r s o f).elim (k 0) fun h => h.elim (k 1) (k 2)
private lemma w3b_U : ∃ C > 0, ∀ {n S}, 4 ≤ n → IsMaxVolumeInscribed n S → volumeDeficit S ≤
  fejesTothConstant / n + C / (n : ℝ) ^ ((4 : ℝ) / 3) :=
 let ⟨C, p, u⟩ := exists_inscribed_volumeDeficit_upper_bound
 ⟨C, p, fun h s => let ⟨T, i, d⟩ := u _ h; (sub_le_sub_left (s.2 T i) _).trans d⟩
private lemma w3b_D : ∃ (N D : ℕ), 4 ≤ N ∧ ∀ (n : ℕ), N ≤ n → ∀ S, IsMaxVolumeInscribed n S → w3b_B
  S (1 / 2) ∧ (∀ q, ‖q‖ = 1 → ∃ x ∈ S, ‖q - x‖ ≤ 250 / √n) ∧ (∀ p ∈ facetsOf S, 1 - 31250 /
  (n : ℝ) ≤ p.2) ∧ (∀ u v : S, (oneSkeleton S).Adj u v → ‖u.1 - v.1‖ ≤ 500 / √n) ∧ (∀ x ∈ S,
  ∀ y ∈ S, x ≠ y → 1 / 10 ^ 10 / √n ≤ ‖x - y‖) ∧ (∀ u : S, vertexDegree (oneSkeleton S)
  u ≤ D) := by
 classical
 obtain ⟨Cu, T, up⟩ := w3b_U
 obtain ⟨p2, -, u4, s1, -, -, -, fl, -, tp⟩ := w3b_k; set K := 10000 * (Cu + 1)
 have K0 : 0 < K := mul_pos (by norm_num1) (add_pos T one_pos)
 refine ⟨max (10 ^ 8) ⌈K ^ 3⌉₊, 1002 ^ 3 * 10 ^ 30, (by norm_num1 : 4 ≤ 10 ^ 8).trans (le_max_left
  ..), fun n
  hn S C => ?_⟩
 have h8 := (le_max_left ..).trans hn; have k : 4 ≤ n := by omega
 have E : (10 ^ 8 : ℝ) ≤ n := (by norm_num1 : (10 ^ 8 : ℝ) = ((10 ^ 8 : ℕ) : ℝ)) ▸ Nat.cast_le.mpr
  h8
 obtain ⟨g, -, O⟩ := w3b_n k
 have j := C.1.2; set D := volumeDeficit S; let F := facetsOf S
 have Du : D ≤ fejesTothConstant / n + 1 / 10000 / n := by
  have r1 : K ≤ (n : ℝ) ^ (1 / 3 : ℝ) := (by rw [← rpow_natCast K 3, ← rpow_mul K0.le,
   show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num1, Real.rpow_one] : (K ^ 3) ^ (1 / 3 : ℝ) = K) ▸
    (rpow_le_rpow (pow_nonneg K0.le 3) ((Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right ..).trans hn))) (by norm_num1))
  refine (up k C).trans (add_le_add_right ?_ _)
  rw [show ((4 : ℝ) / 3) = 1 / 3 + 1 by norm_num1, rpow_add_one g.ne', div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (rpow_pos_of_pos g _)).mpr (by
   linarith only [r1])) g.le
 have D2 : D ≤ 24 / n := Du.trans (by
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((add_le_add_left fl _).trans (by norm_num1)) g.le)
 have Z : D ≤ 1 / 10 ^ 6 := D2.trans ((div_le_iff₀ g).mpr ((by norm_num1 : (24 : ℝ) ≤
  1 / 10 ^ 6 * 10 ^ 8).trans (mul_le_mul_of_nonneg_left E (by norm_num1))))
 obtain ⟨ps, G⟩ := maxVolumeInscribed_simplicial k C; have X : w3b_B S (9 / 10) := by
  obtain ⟨o, ho, a, ha, b, i, c, hc, Q⟩ := exists_noncoplanar_of_polyVolume_pos ps
  obtain ⟨_, r, hr, bq⟩ := ball_subset_tetrahedron Q
  refine w3b_s hr (bq.trans (convexHull_mono fun x I => by
   rcases I with rfl|rfl|rfl|rfl <;> assumption)) fun p B => le_of_not_gt fun lt => ?_
  obtain ⟨u, su, -⟩ := w3b_f B; set m := (19 / 20 : ℝ) • p.1; refine (w3b_d j (U := ball m (1 /
   20)) (fun z H => ?_) (by norm_num1) ((ofReal_le_ofReal (by linarith only [u4])).trans_eq
   (w3b_o m (by norm_num1)).symm)).not_gt (Z.trans_lt (by norm_num1 : _ < (1 / 2000 : ℝ)))
  rw [mem_ball, dist_eq_norm] at H
  refine ⟨mem_ball_zero_iff.mpr ((sub_add_cancel z m ▸ norm_add_le (z - m) m).trans_lt (by
   rw [norm_smul, u, Real.norm_of_nonneg (by norm_num1)]; linarith only [H])), fun hK => ?_⟩
  have h := (abs_lt.mp ((abs_real_inner_le_norm (z - m) p.1).trans_lt (by rwa [u, mul_one]))).1
  rw [inner_sub_left, real_inner_smul_left, w3b_3 u] at h
  linarith only [h, lt, inner_le_hull su hK]
 have i : w3b_B S (1 / 2) := (ball_subset_ball (by norm_num1)).trans X
 have bj := (simplicial_edge_iff_posFacet p2 i j G).2.1
 have J := w3b_G k C.1.1 j i G; obtain ⟨Fc, Fp, pV⟩ := w3b_e k S
 set A := 3 * polyVolume S / ((2 * n - 4 : ℕ) : ℝ); have hA : 6 ≤ A * n := by
  dsimp only [A]; rw [div_mul_eq_mul_div, le_div_iff₀ Fp, Fc, pV]; linarith only [E,
   mul_le_mul_of_nonneg_right pi_bounds_d4.1.le
   g.le, mul_le_mul_of_nonneg_right Z g.le]
 have vr : 100 * ∑ p ∈ F, (w3b_A S p - A) ^ 2 ≤ 1 / n := by
  have D0 := sub_nonneg.mpr (polyVolume_le_unitBallVolume C.1)
  have rm : 2 * √3 * π * D / (n - 2) ≤ 1 / 1000 / n := (div_le_div_iff₀ (sub_pos.mpr ((by norm_num1
   : (2 : ℝ) < 10 ^ 8).trans_le E)) g).mpr (((mul_assoc ..).trans_le (mul_le_mul tp ((le_div_iff₀
   g).mp D2)
    (mul_nonneg D0 g.le) (by norm_num1))).trans (by linarith only [E]))
  have s0 := sum_nonneg (s := F) fun p _ => sq_nonneg (w3b_A S p - A)
  have d6 : 1 / 10000 / n + 1 / 1000 / (n : ℝ) ≤ 1 / 600 * (1 / n) := by
   rw [← add_div, mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num1) g.le
  linarith only [Du, J.2.2.2, rm, d6, s0, sum_nonneg fun p h => mul_nonneg (w3b_a i h) (w3b_0 S
   p).2, mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right s1 (by norm_num1 : (0 : ℝ) ≤ 6))
   s0]
 let M := F.filter fun p => w3b_A S p * n < 3 ∨ 625 < w3b_P S p * n
 let L p := 100 * (w3b_A S p - A) ^ 2 + w3b_A S p * w3b_P S p / 24
 have bc : (M.card : ℝ) * 78 ≤ 25 * n := by
  have h1 := ((by rw [sum_const, nsmul_eq_mul] : (M.card : ℝ) * 78 = ∑ _ ∈ M, (78 : ℝ)).trans_le
   (sum_le_sum fun p B => show 78 ≤ L p * n ^ 2 by
    obtain ⟨pf, c⟩ := mem_filter.mp B; have an := mul_nonneg (w3b_a i pf) g.le
    rw [show L p * n ^ 2 = 100 * (A * n - w3b_A S p * n) ^ 2 + w3b_A S p * n * (w3b_P S p * n)
     / 24 by dsimp only [L]; ring1]; exact (lt_or_ge (w3b_A S p * n) 3).elim (fun t => by
     linarith only [pow_le_pow_left₀ w3b_k.2.1.le (by
      linarith only [hA, t] :
      3 ≤ A * n - w3b_A S p * n) 2, mul_nonneg an (mul_nonneg (w3b_0 S p).1 g.le)])
     fun t => by
      linarith only [sq_nonneg (A * n - w3b_A S p * n), mul_le_mul t (c.resolve_left
       t.not_gt).le (by norm_num1) an])).trans_eq
   (sum_mul ..).symm
  have h2 := (sum_le_sum_of_subset_of_nonneg (show M ⊆ F from filter_subset ..) fun p h _ =>
   add_nonneg (mul_nonneg (by norm_num1) (sq_nonneg _)) (div_nonneg (mul_nonneg (w3b_a i h)
    (w3b_0 S p).1)
    (by
    norm_num1 : (0 : ℝ) ≤
    24))).trans (by
     rw [sum_add_distrib, ← mul_sum, ← Finset.sum_div]
     linarith only [vr, J.2.2.1.trans D2, add_div (1 : ℝ) 24 n] : ∑ p ∈ F, L p ≤ 25 / n)
  exact (h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))).trans_eq (by
   rw [sq, ← mul_assoc, div_mul_cancel₀ _ g.ne'])
 obtain ⟨x, I, xn⟩ := exists_mem_notMem_of_card_lt_card (s := M.biUnion fun p => S.filter fun v =>
  inner ℝ v p.1 = p.2) (by
   rw [C.1.1]; refine Nat.cast_lt (α := ℝ).mp ((Nat.cast_le.mpr (card_biUnion_le.trans
    ((sum_le_sum fun p h => (G p (mem_filter.mp h).1).le).trans_eq (by
     rw [sum_const, smul_eq_mul])))).trans_lt ?_)
   rw [Nat.cast_mul, Nat.cast_ofNat]; linarith only [bc, g])
 have P := sq_sqrt g.le; have W := w3b_K k E C X G I fun v Y => by
  obtain ⟨_, p, f⟩ := (bj x I v.1 v.2).mp Y
  have pr : w3b_P S p ≤ 625 / n := (le_div_iff₀ g).mpr (le_of_not_gt fun l => xn (mem_biUnion.mpr
   ⟨p, mem_filter.mpr ⟨f.1, Or.inr l⟩, mem_filter.mpr ⟨I, f.2.2.2.2.1⟩⟩))
  refine le_of_sq_le_sq ((?_ : _ ≤ w3b_P S p).trans (pr.trans_eq (by rw [div_pow, P]; ring1)))
   (div_nonneg (by norm_num1) O.le)
  let w := w3b_w S p; change _ ≤ ‖w.2.1 - w.1‖ ^ 2 + ‖w.2.2 - w.2.1‖ ^ 2 + ‖w.1 - w.2.2‖ ^ 2
  have a := sq_nonneg ‖w.2.1 - w.1‖; have b := sq_nonneg ‖w.2.2 - w.2.1‖
  have c := sq_nonneg ‖w.1 - w.2.2‖
  rcases w3b_Y j i G f with e|e|e <;> injection e with x y <;> rw [x, y]
  exacts [le_add_of_le_of_nonneg (le_add_of_nonneg_right b) c,
   le_add_of_le_of_nonneg (le_add_of_nonneg_left a) c, le_add_of_nonneg_left (add_nonneg a b)]
 have fh (p) (B : p ∈ F) : 1 - 31250 / (n : ℝ) ≤ p.2 := let ⟨y, m, d⟩ := W p.1 (w3b_f B).1; (by
   rw [div_pow, P]; ring1 : 1 - 31250 / (n : ℝ) = 1 - (250 / √n) ^ 2 / 2) ▸ (w3b_c (j y m)
    (w3b_f B).1
    (norm_sub_rev p.1 y ▸ d)).trans ((w3b_f B).2.1 y m)
 have V (u v : S) (Y : (oneSkeleton S).Adj u v) : ‖u.1 - v.1‖ ≤ 500 / √n := by
  obtain ⟨_, p, f⟩ := (bj u.1 u.2 v.1 v.2).mp Y
  exact le_of_sq_le_sq ((w3b_r (j _ u.2) (j _ v.2) (w3b_f f.1).1 f.2.2.2.2.1 f.2.2.2.2.2.1 (w3b_h
   i f.1).2.le).trans (by
    rw [div_pow, P, show (500 : ℝ) ^ 2 / n = 8 * (31250 / n) by ring1]
    linarith only [fh p f.1])) (div_nonneg (by norm_num1) O.le)
 have se {y z} (yS : y ∈ S) (zS : z ∈ S) (yz : y ≠ z) := w3b_M k E C Z X G J.1 J.2.1 W V yS zS yz
 refine ⟨i, W, fh, V, fun _ a _ b => se a b, fun u => ?_⟩
 rw [vertexDegree_eq_card_filter]; set d := 1 / (2 * 10 ^ 10) / √n; set R := 501 / √n
 have dp : 0 < d := div_pos (by norm_num1) O; have R0 : 0 ≤ R := div_nonneg (by norm_num1) O.le
 have u0 := zero_lt_four.trans_le u4
 have le := (measure_biUnion_finset (s := univ.filter fun v : S => (oneSkeleton S).Adj u v) (f :=
  fun v => ball v.1 d) (fun a _ b _ ne => ball_disjoint_ball (by
   rw [dist_eq_norm, show d + d = 1 / 10 ^ 10 / √n by dsimp only [d]; ring1]
   exact se a.2 b.2 (Subtype.coe_ne_coe.mpr ne)))
  fun _ _ => measurableSet_ball).symm.trans_le <| measure_mono (μ := volume) (t := ball u.1 R) <|
   iUnion₂_subset fun v Q z H => mem_ball.mpr (by
    rw [mem_ball, dist_eq_norm] at H; rw [dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub z v.1 u.1).trans_lt ((add_lt_add_of_lt_of_le H
     (norm_sub_rev u.1 v.1 ▸ V u v (mem_filter.mp Q).2)).trans_le (by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num1) O.le)))
 simp only [w3b_o _ dp.le, w3b_o _ R0, sum_const, nsmul_eq_mul, ← ofReal_natCast,
  ← ofReal_mul (Nat.cast_nonneg _)] at le
 rw [ofReal_le_ofReal_iff (mul_nonneg u0.le (pow_nonneg R0 3)), show unitBallVolume * R ^ 3 =
  (1002 * 10 ^ 10) ^ 3 * (unitBallVolume * d ^ 3) by dsimp only [d, R]; ring1] at le
 exact Nat.cast_le (α := ℝ).mp ((le_of_mul_le_mul_right le (mul_pos u0 (pow_pos dp 3))).trans_eq
  (by norm_num1))
open Classical in
private lemma w3b_O : ∃ i Cr : ℝ, 0 < i ∧ 0 < Cr ∧ ∀ n : ℕ, 4 ≤ n → ∀ S, IsMaxVolumeInscribed n S →
  fejesTothConstant / (n : ℝ) + (i / (n : ℝ) ^ 2) * (∑ u : S, ∑ v ∈ univ.filter (fun v : S =>
  (oneSkeleton S).Adj u v), (‖u.1 - v.1‖ / hexEdgeScale n - 1) ^ 2) - Cr / (n : ℝ) ^ 2 ≤
  volumeDeficit S := by
 obtain ⟨N, _, -, dl⟩ := w3b_D; obtain ⟨Cu, E, up⟩ := w3b_U
 obtain ⟨p2, h3, -, L, K, s3, ft, fl, -, tp⟩ := w3b_k; set C := fejesTothConstant + Cu
 have k := add_pos ft E; set M := max N ⌈10 ^ 5 * (C + 1)⌉₊; set i : ℝ := 1 / 10 ^ 17
 set R := 3 * 10 ^ 5 * ((26 + 3 * C) ^ 2 + 31250 ^ 2); have F : 0 < i := by norm_num1
 have I : 0 < R := by dsimp only [R]; linarith only [sq_nonneg (26 + 3 * C)]
 refine ⟨i, max (32 * C + 2 * R) (24 * (M : ℝ) ^ 3), F, lt_max_of_lt_left (add_pos (mul_pos (by
  norm_num1) k) (mul_pos two_pos I)), fun
  n D S t => ?_⟩
 obtain ⟨e, H, G⟩ := w3b_n D; have l := sq_pos_of_pos e; obtain ⟨T, ph⟩ := pi_bounds_d4
 have Q := div_pos (mul_pos (by norm_num1 : (0 : ℝ) < 8) pi_pos) s3
 set s := √(8 * π / √3); have Y := sqrt_pos.mpr Q; have qs := sq_sqrt Q.le
 have hq : 3 * s ^ 4 = 64 * π ^ 2 := by
  rw [show s ^ 4 = (s ^ 2) ^ 2 by ring1, qs, div_pow, sq_sqrt h3.le]; ring1
 have Z : 3 ≤ s := le_of_sq_le_sq (by rw [qs, le_div_iff₀ s3]; linarith only [T, K]) Y.le
 have sc (r : ℝ) : r / hexEdgeScale n = r * √n / s := by
  unfold hexEdgeScale; rw [div_mul_eq_div_div, sqrt_div Q.le, div_div_eq_mul_div]
 have j := t.1.2; have W : 0 ≤ volumeDeficit S := sub_nonneg.mpr (polyVolume_le_unitBallVolume t.1);
  have P := sq_sqrt
  e.le
 by_cases lt : n < M
 · have m3 := pow_le_pow_left₀ e.le (Nat.cast_le.mpr lt.le : (n : ℝ) ≤ M) 3
   have eb (u v : S) : (‖u.1 - v.1‖ / hexEdgeScale n - 1) ^ 2 ≤ n := by
    have q := (div_le_iff₀ Y).mpr (mul_comm s √n ▸ mul_le_mul_of_nonneg_right
     ((norm_sub_le u.1 v.1).trans (by rw [j _ u.2, j _ v.2]; linarith only [Z])) G.le)
    rw [← P, sc, sq_le_sq, abs_of_pos G]; exact abs_le.mpr ⟨by
     linarith only [one_le_sqrt.mpr H, div_nonneg (mul_nonneg (norm_nonneg (u.1 - v.1)) G.le)
      Y.le], (sub_le_self _ zero_le_one).trans q⟩
   have sm : (∑ u : S, ∑ v ∈ univ.filter fun v : S => (oneSkeleton S).Adj u v,
    (‖u.1 - v.1‖ / hexEdgeScale n - 1) ^ 2) ≤ (M : ℝ) ^ 3 := ((sum_le_sum fun u _ =>
    (sum_le_sum fun v _ => eb u v).trans (sum_le_univ_sum_of_nonneg fun _ => e.le)).trans_eq
    (show (∑ _ : S, ∑ _ : S, (n : ℝ)) = n ^ 3 by
     simp only [sum_const, card_univ, Fintype.card_coe, t.1.1, nsmul_eq_mul]; ring1)).trans m3
   refine (sub_nonpos.mpr ((le_div_iff₀ l).mpr ?_)).trans W
   rw [add_mul, mul_right_comm (i / n ^ 2), div_mul_cancel₀ _ l.ne', sq, ← mul_assoc,
    div_mul_cancel₀ _ e.ne']
   have h1 := (mul_le_of_le_one_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (by norm_num1 : i ≤ 1)).trans sm
   linarith only [h1, mul_le_mul fl ((le_self_pow₀ H (by norm_num1 : 3 ≠ 0)).trans m3) e.le
    (by norm_num1 : (0 : ℝ) ≤ 23), le_max_right (32 * C + 2 * R) (24 * (M : ℝ) ^ 3)]
 have hM : M ≤ n := not_lt.mp lt; have V : 10 ^ 5 * (C + 1) ≤ n := (Nat.le_ceil _).trans
  (Nat.cast_le.mpr (le_trans (le_max_right ..) hM))
 obtain ⟨q, -, fh, ed, -, -⟩ := dl n (le_trans (le_max_left ..) hM) S t
 have m := (maxVolumeInscribed_simplicial D t).2; have Dl : volumeDeficit S ≤ C / n := ((up D
  t).trans (add_le_add_right (div_le_div_of_nonneg_left E.le e ((Real.rpow_one
   (n : ℝ)).symm.trans_le (rpow_le_rpow_of_exponent_le H (by norm_num1 : (1 : ℝ) ≤ 4 / 3))))
   _)).trans_eq (add_div ..).symm
 have bj := (simplicial_edge_iff_posFacet p2 q j m).2.1
 have hg := w3b_G D t.1.1 j q m; obtain ⟨Fc, Fp, pV⟩ := w3b_e D S
 set A := 3 * polyVolume S / ((2 * n - 4 : ℕ) : ℝ); have U : (n : ℝ) ≤ 2 * n - 4 := by
  linarith only [V, k]
 have Ad : |A * n - 2 * π| ≤ (26 + 3 * C) / n := by
  have dn := (le_div_iff₀ e).mp Dl
  rw [show A * n - 2 * π = (8 * π - 3 * (volumeDeficit S * n)) / (2 * n - 4) by
   dsimp only [A]; rw [Fc, pV, div_mul_eq_mul_div, div_sub' (e.trans_le U).ne']; congr 1;
   ring1, abs_div, abs_of_pos (e.trans_le U)]
  exact div_le_div₀ (add_nonneg (by norm_num1) (mul_nonneg w3b_k.2.1.le k.le)) (abs_le.mpr ⟨by
   linarith only [T, dn, k], by
   linarith only [ph, mul_nonneg W e.le, k]⟩) e U
 obtain ⟨A1, A2⟩ := abs_le.mp (Ad.trans ((div_le_iff₀ e).mpr (by linarith only [V, k]) : (26 + 3 *
  C) / n ≤ 1 / 10)); set S1 := ∑ p ∈ facetsOf S, (w3b_A S p - A) ^ 2
 set S2 := ∑ p ∈ facetsOf S, w3b_A S p * w3b_Q S p; have X : (i / (n : ℝ) ^ 2) * (∑ u : S, ∑ v ∈
  univ.filter (fun v : S => (oneSkeleton S).Adj u v), (‖u.1 - v.1‖ / hexEdgeScale n - 1) ^ 2) ≤ i
  * (3 * 10 ^ 5 * S1 + 2 * 10 ^ 15 * S2 + 2 * R / n ^ 2) := by
  rw [div_mul_eq_mul_div, mul_div_assoc]; refine mul_le_mul_of_nonneg_left ((div_le_iff₀ l).mpr
   ?_) F.le; rw [w3b_N j q m fun r => (r / hexEdgeScale n - 1) ^ 2]
  have b1 : 6 ≤ A * n := by linarith only [A1, T]
  have b2 : A * n ≤ 7 := by linarith only [A2, ph]
  have ad2 := (sq_abs (A * n - 2 * π) ▸ pow_le_pow_left₀ (abs_nonneg _) Ad 2).trans_eq
   (div_pow ..)
  have r0 : R / (n : ℝ) ^ 2 = 3 * 10 ^ 5 * ((26 + 3 * C) ^ 2 / n ^ 2 + 31250 ^ 2 / n ^ 2) := by
   dsimp only [R]; ring1
  refine (sum_le_sum (g := fun p => 3 * 10 ^ 5 * (w3b_A S p - A) ^ 2 * n ^ 2 + 2 * 10 ^ 15 *
   (w3b_A S p * w3b_Q S p) * n ^ 2 + R / n ^ 2) fun p B => ?_).trans ?_
  · have f := w3b_F j q m B; have b := isPosFacet_basic m f; have hi := w3b_1 j B
    have fn := mul_nonneg (w3b_f B).2.2.le e.le; have hp := (w3b_h q B).1
    set w := w3b_w S p; set a := ‖w.2.1 - w.1‖ * √n; set d := ‖w.2.2 - w.2.1‖ * √n
    set c := ‖w.1 - w.2.2‖ * √n
    have o {x y z} (g : IsPosFacet S x y z p) : 0 ≤ ‖y - x‖ * √n ∧ ‖y - x‖ * √n ≤ 500 :=
     ⟨mul_nonneg (norm_nonneg _) G.le, (le_div_iff₀ G).mp (by
      rw [norm_sub_rev]; exact ed ⟨x, g.2.1⟩ ⟨y, g.2.2.1⟩ ((bj x g.2.1 y g.2.2.1).mpr ⟨_, p, g⟩))⟩
    obtain ⟨a0, a5⟩ := o f; obtain ⟨d0, d5⟩ := o b.2.2.2.1; obtain ⟨c0, c5⟩ := o b.2.2.2.2.1
    have hr : 16 * (facetArea S p * n) ^ 2 =
      2 * (a ^ 2 * d ^ 2 + d ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) - a ^ 4 - d ^ 4 - c ^ 4 := by
     simp only [a, d, c, mul_pow, show √(n : ℝ) ^ 4 = (√n ^ 2) ^ 2 by ring1, P]
     linear_combination (n : ℝ) ^ 2 * (w3b_H m f).2.1
    have J := add_le_add (add_le_add (w3b_R a0 a5 d0 d5 c0 c5 fn hp hi b1 b2 Z hq hr)
     (w3b_R d0 d5 c0 c5 a0 a5 fn hp hi b1 b2 Z hq (by rw [hr]; ring1)))
     (w3b_R c0 c5 a0 a5 d0 d5 fn hp hi b1 b2 Z hq (by rw [hr]; ring1))
    have sh : p.2 * (facetArea S p * n) * ((a - d) ^ 2 + (d - c) ^ 2 + (c - a) ^ 2) =
      p.2 * facetArea S p * w3b_Q S p * n ^ 2 := by
     unfold w3b_Q; simp only [w, a, d, c, ← sub_mul, mul_pow, P]; ring1
    have fh2 := (pow_le_pow_left₀ (sub_nonneg.mpr hi) (sub_le_comm.mp (fh p B)) 2).trans_eq
     (div_pow ..)
    simp only [sc, w3b_A, r0]; linarith only [J, sh, ad2, fh2]
  · simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, hg.1, nsmul_eq_mul, add_mul,
     div_mul_cancel₀ _ l.ne']
    refine add_le_add_right ((mul_le_mul_of_nonneg_right (Fc.trans_le (sub_le_self _ (by
     norm_num1))) (div_nonneg I.le l.le)).trans ?_) _
    rw [mul_div_assoc', sq, mul_comm (2 : ℝ), mul_assoc, mul_div_mul_left _ _ e.ne']
    exact div_le_self (mul_nonneg zero_le_two I.le) H
 have De := (div_le_div₀ (mul_nonneg (by norm_num1) (div_nonneg k.le e.le))
  ((mul_le_mul_of_nonneg_right tp W).trans
  (mul_le_mul_of_nonneg_left Dl (by norm_num1))) (div_pos e two_pos) (by
   linarith only [V, k] : (n : ℝ) / 2 ≤ n - 2)).trans_eq
  (by rw [← mul_div_assoc, div_div, sq]; ring1 : _ = 32 * C / n ^ 2)
 have O : 0 ≤ S1 := sum_nonneg fun _ _ => sq_nonneg _
 have c2 := (add_div (32 * C) (2 * R) (n ^ 2)).symm.trans_le
  (div_le_div_of_nonneg_right (le_max_left _ (24 * (M : ℝ) ^ 3)) l.le)
 have r2 := mul_le_of_le_one_left (div_nonneg (add_nonneg I.le I.le) l.le) (by norm_num1 : i ≤ 1)
 rw [← two_mul] at r2
 rw [mul_add, mul_add, show i * (3 * 10 ^ 5 * S1) = 3 / 10 ^ 12 * S1 by dsimp only [i]; ring1,
  show i * (2 * 10 ^ 15 * S2) = 1 / 50 * S2 by dsimp only [i]; ring1] at X
 linarith only [hg.2.2.2, X, De, c2, r2, mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right L
  (by norm_num1 : (0 : ℝ) ≤ 6)) O, O,
  sum_nonneg fun p h => mul_nonneg (w3b_a q h) (w3b_0 S p).2]
end w3b_s

private lemma maxVolumeInscribed_delone_and_bounded_degree :
    ∃ (N₁ D_max : ℕ), 4 ≤ N₁ ∧ ∀ (n : ℕ), N₁ ≤ n →
      ∀ (S : Finset (EuclideanSpace ℝ (Fin 3))), IsMaxVolumeInscribed n S →
        Metric.ball 0 (1 / 2) ⊆ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 3))) ∧
        (∀ q : EuclideanSpace ℝ (Fin 3), ‖q‖ = 1 →
          ∃ x ∈ S, ‖q - x‖ ≤ 250 / Real.sqrt (n : ℝ)) ∧
        (∀ p ∈ facetsOf S, 1 - 31250 / (n : ℝ) ≤ p.2) ∧
        (∀ u v : S, (oneSkeleton S).Adj u v → ‖u.1 - v.1‖ ≤ 500 / Real.sqrt (n : ℝ)) ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 10 ^ 10 : ℝ) / Real.sqrt (n : ℝ) ≤ ‖x - y‖) ∧
        (∀ u : S, vertexDegree (oneSkeleton S) u ≤ D_max) := w3b_D

open Classical in
/-- Quantitative coercive Fejes Toth lower bound on the volume deficit of any maximum-volume
inscribed `n`-vertex polyhedron (`n >= 4`), controlling the sum of squared relative edge-length
deviations from `hexEdgeScale n` across all directed `1`-skeleton edges up to `O(1 / n^2)`. -/
theorem maxVolumeInscribed_coercive_volumeDeficit_lower_bound :
    ∃ c_str C_rem : ℝ, 0 < c_str ∧ 0 < C_rem ∧
      ∀ n : ℕ, 4 ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        IsMaxVolumeInscribed n S →
        fejesTothConstant / (n : ℝ) +
          (c_str / (n : ℝ) ^ 2) *
            (∑ u : S, ∑ v ∈ Finset.univ.filter (fun v : S => (oneSkeleton S).Adj u v),
              (‖u.1 - v.1‖ / hexEdgeScale n - 1) ^ 2) -
          C_rem / (n : ℝ) ^ 2 ≤ volumeDeficit S := w3b_O

/-- Quantitative two-sided Fejes Toth asymptotic for the volume deficit of every maximum-volume
inscribed `n`-vertex polyhedron (`n >= 4`), with error `O(1 / n^(4/3))`. -/
theorem maxVolumeInscribed_fejesToth_asymptotic :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 4 ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        IsMaxVolumeInscribed n S →
        |volumeDeficit S - fejesTothConstant / (n : ℝ)| ≤ C / (n : ℝ) ^ ((4 : ℝ) / 3) := by
  obtain ⟨u, hu, up⟩ := w3b_U; obtain ⟨c, r, hc, hr, lo⟩ := w3b_O
  refine ⟨max u r, hu.trans_le (le_max_left ..), fun n hn S hS => abs_le.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨np, n1, -⟩ := w3b_n hn; have p := Real.rpow_pos_of_pos np (4 / 3)
    have q : (n : ℝ) ^ ((4 : ℝ) / 3) ≤ n ^ 2 := Real.rpow_natCast (n : ℝ) 2 ▸
      Real.rpow_le_rpow_of_exponent_le n1 (by norm_num1)
    classical
    have s0 : 0 ≤ ∑ u : S, ∑ v ∈ Finset.univ.filter fun v : S => (oneSkeleton S).Adj u v,
      (‖u.1 - v.1‖ / hexEdgeScale n - 1) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [lo n hn S hS, mul_nonneg (div_nonneg hc.le (sq_nonneg (n : ℝ))) s0,
      (div_le_div_of_nonneg_left hr.le p q).trans (div_le_div_of_nonneg_right (le_max_right u r)
      p.le)]
  · exact sub_le_iff_le_add'.mpr ((up hn hS).trans (add_le_add_right (div_le_div_of_nonneg_right
      (le_max_left u r) (Real.rpow_nonneg n.cast_nonneg (4 / 3))) _))

section w4_s
open Complex Filter MeasureTheory Metric Real Set
open intervalIntegral (integral_of_le)
private lemma w4_p3 : 3 < π := by linarith only [pi_bounds_d4.1]
private lemma w4_p2 : 0 < 2 * π := by positivity
private lemma w4_ns (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, sq, sq]
private lemma w4_s3 : 0 < √3 ∧ √3 ^ 2 = 3 := ⟨sqrt_pos.mpr zero_lt_three, sq_sqrt zero_lt_three.le⟩
private noncomputable def w4_om : ℂ := (1 + √3 * I) / 2
private lemma w4_on : w4_om.re = 1 / 2 ∧ w4_om.im = √3 / 2 ∧ ‖w4_om‖ = 1 := by
  have h : w4_om.re = 1 / 2 ∧ w4_om.im = √3 / 2 := by simp [w4_om, add_div]
  exact ⟨h.1, h.2, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by norm_num [w4_ns, h, div_pow, w4_s3.2])⟩
private lemma w4_ls {a b : ℝ} (h : 0 ≤ b) (q : a ^ 2 ≤ b ^ 2) : a ≤ b := (abs_le_of_sq_le_sq' q h).2
private lemma w4_ml {a b c : ℝ} (h : 0 ≤ c) (q : a ≤ b) : c * a ≤ c * b :=
  mul_le_mul_of_nonneg_left q h
private lemma w4_mr {a b c : ℝ} (h : 0 ≤ c) (q : a ≤ b) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right q h
private lemma w4_sq {a b : ℝ} (h : 0 ≤ a) (q : a ≤ b) : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ h q 2
private lemma w4_s2 (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  linarith only [sq_nonneg (‖a‖ - ‖b‖), w4_sq (norm_nonneg _) (norm_sub_le a b)]
private lemma w4_ad {a b t : ℝ} (h : 0 < t) : |a ^ 2 - b ^ 2| ≤ t * b ^ 2 + (t⁻¹ + 1) * (a - b) ^ 2
    := by
  have q : 2 * |b| * |a - b| ≤ t * b ^ 2 + t⁻¹ * (a - b) ^ 2 := le_of_mul_le_mul_left (a := t) (by
    rw [mul_add, mul_inv_cancel_left₀ h.ne', ← sq_abs b, ← sq_abs (a - b)]
    linarith only [sq_nonneg (t * |b| - |a - b|)]) h
  refine (by ring1 : a ^ 2 - b ^ 2 = 2 * b * (a - b) + (a - b) ^ 2) ▸ (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_sq]; linarith only [q]
private lemma w4_hl {f g : ℤ → ℝ} {A B : ℝ} (u : HasSum f A) (v : HasSum g B) (h : ∀ m, f m ≤ g m) :
    A ≤ B := u.tsum_eq.symm.trans_le ((u.summable.tsum_le_tsum h v.summable).trans_eq v.tsum_eq)
private lemma w4_ic {E : Type*} [MeasureSpace E] {s : Set E} (h : volume s ≠ ⊤) (c : ℝ) :
    IntegrableOn (fun _ => c) s := integrableOn_const h ENNReal.coe_ne_top
private lemma w4_iO {E F : Type*} [MeasureSpace E] [RCLike F] [MeasurableSpace F] [BorelSpace F] {f
    : E → F} {s : Set E} {C : ℝ} (hs : MeasurableSet s) (h : volume s ≠ ⊤) (m : Measurable f) (b : ∀
    x ∈ s, ‖f x‖ ≤ C) : IntegrableOn f s := (w4_ic h C).mono' m.aestronglyMeasurable
  (ae_restrict_of_forall_mem hs b)
private lemma w4_jO {F : Type*} [RCLike F] [MeasurableSpace F] [BorelSpace F] {f : ℝ → F} {a b C :
    ℝ} (m : Measurable f) (h : ∀ x ∈ Ioo a b, ‖f x‖ ≤ C) : IntegrableOn f (Ioo a b) := w4_iO
  measurableSet_Ioo measure_Ioo_lt_top.ne m h
private lemma w4_qi {F : Type*} [RCLike F] [MeasurableSpace F] [BorelSpace F] {r C : ℝ} {f : ℂ → F}
    (m : Measurable f) (b : ∀ w ∈ ball 0 r, ‖f w‖ ≤ C) : IntegrableOn (fun w => ‖f w‖ ^ 2) (ball 0
      r) := w4_iO measurableSet_ball measure_ball_lt_top.ne (m.norm.pow_const 2) fun w h =>
  (Real.norm_of_nonneg (sq_nonneg _)).trans_le (w4_sq (norm_nonneg _) ((b w h).trans (le_max_right 0
    C)))
private lemma w4_il {E : Type*} [MeasureSpace E] {s : Set E} (hs : MeasurableSet s) {f u v : E → ℝ}
    (hf : IntegrableOn f s) (hu : IntegrableOn u s) (hv : IntegrableOn v s) (a b : ℝ) (h : ∀ x ∈ s,
    f x ≤ a * u x + b * v x) : (∫ x in s, f x) ≤ a * (∫ x in s, u x) + b * ∫ x in s, v x :=
    (setIntegral_mono_on hf ((hu.const_mul a).add (hv.const_mul b)) hs h).trans_eq
  ((integral_add (hu.const_mul a) (hv.const_mul b)).trans (by simp only [integral_const_mul]))
private lemma w4_sw {F : Type*} [RCLike F] [MeasurableSpace F] [BorelSpace F] {a : ℝ} {t : Set ℝ} {K
    : ℝ × ℝ → F} {C : ℝ} (ht : MeasurableSet t) (ut : volume t ≠ ⊤) (m : Measurable K) (b : ∀ p ∈
    Ioo 0 a ×ˢ t, ‖K p‖ ≤ C) : Integrable K ((volume.restrict (Ioo 0 a)).prod (volume.restrict t)) ∧
    (∫ x in Ioo 0 a, ∫ y in t, K (x, y)) = ∫ y in t, ∫ x in Ioo 0 a, K (x, y) := by
  have i : IntegrableOn K (Ioo 0 a ×ˢ t) (.prod volume volume) := w4_iO (measurableSet_Ioo.prod ht)
    ((Measure.prod_prod _ t : (volume : Measure (ℝ × ℝ)) _ = _) ▸ ENNReal.mul_ne_top
    measure_Ioo_lt_top.ne ut) m b
  have e := setIntegral_prod K i; rw [IntegrableOn, ← Measure.prod_restrict] at i
  exact ⟨i, e.symm.trans (by rw [← Measure.prod_restrict]; exact integral_prod_symm K i)⟩
private lemma w4_ip {t : ℝ} (h : 0 ≤ t) (k : ℕ) : (∫ x in Ioo 0 t, x ^ k) = t ^ (k + 1) / (k + 1) :=
  by rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le h, integral_pow,
       zero_pow k.succ_ne_zero, sub_zero]
private lemma w4_ri {q : ℝ → ℂ} {r B : ℝ} (hr : 0 < r) (m : Measurable q) (b : ∀ x ∈ Ioo 0 r, ‖q x‖
    ≤ B) : IntegrableOn (fun x => x * ‖q x‖ ^ 2) (Ioo 0 r) := w4_jO (measurable_id'.mul
  (m.norm.pow_const 2)) fun x h => (Real.norm_of_nonneg (mul_nonneg h.1.le (sq_nonneg _))).trans_le
    (mul_le_mul h.2.le (w4_sq (norm_nonneg _) (b x h)) (sq_nonneg _) hr.le)
private lemma w4_pm (b : ℂ) (k : ℕ) : Measurable fun x : ℝ => b * x ^ k := measurable_const.mul
  (continuous_ofReal.pow k).measurable
private lemma w4_pk (b : ℂ) (k : ℕ) {s : ℝ} (x : ℝ) (h : x ∈ Ioo 0 s) : ‖b * (x : ℂ) ^ k‖ ≤ ‖b‖ * s
    ^ k := by
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg h.1.le]
  exact w4_ml (norm_nonneg b) (pow_le_pow_left₀ h.1.le h.2.le k)
private lemma w4_vb (a : ℂ) {r : ℝ} (h : 0 ≤ r) : volume.real (ball a r) = π * r ^ 2 := by
  simp [Measure.real_def, Complex.volume_ball, h, mul_comm]
private noncomputable def w4_ei (x : ℝ) : ℂ := cexp (x * I)
private lemma w4_ec : Continuous w4_ei := Complex.continuous_exp.comp (continuous_ofReal.mul
  continuous_const)
private lemma w4_en (x : ℝ) : ‖w4_ei x‖ = 1 := norm_exp_ofReal_mul_I x
private lemma w4_ea (x y : ℝ) : w4_ei (x + y) = w4_ei x * w4_ei y := by
  simp only [w4_ei, ofReal_add, add_mul, Complex.exp_add]
private lemma w4_ep (n : ℤ) : w4_ei (n * (2 * π)) = 1 := by
  simpa only [w4_ei, ofReal_mul, ofReal_intCast, ofReal_ofNat, mul_assoc] using
    exp_int_mul_two_pi_mul_I n
private lemma w4_de (c x : ℝ) : HasDerivAt (fun t => w4_ei (c * t)) (c * I * w4_ei (c * x)) x :=
  (((hasDerivAt_id x).const_mul c).ofReal_comp.mul_const I).cexp.congr_deriv
    (by simp only [w4_ei, id_eq, mul_one]; ring1)
private noncomputable def w4_pe (x t : ℝ) : ℂ := x * w4_ei t
private lemma w4_pc : Continuous fun p : ℝ × ℝ => w4_pe p.1 p.2 := (continuous_ofReal.comp
  continuous_fst).mul (w4_ec.comp continuous_snd)
private lemma w4_pb {x r : ℝ} (h : 0 ≤ x) (q : x < r) (t : ℝ) : w4_pe x t ∈ ball 0 r := by
  simpa only [mem_ball_zero_iff, w4_pe, norm_mul, Complex.norm_of_nonneg h, w4_en, mul_one] using q
private noncomputable def w4_cf (g : ℂ → ℂ) (m : ℤ) (x : ℝ) : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t
  in 0..2 * π, w4_ei (-m * t) * g (w4_pe x t)
private noncomputable def w4_ur (r : ℝ) (g : ℂ → ℂ) (m : ℤ) : ℝ := 2 * π * ∫ x in Ioo 0 r, x *
  ‖w4_cf g m x‖ ^ 2
private lemma w4_un (r : ℝ) (g : ℂ → ℂ) (m : ℤ) : 0 ≤ w4_ur r g m := mul_nonneg w4_p2.le
  (setIntegral_nonneg measurableSet_Ioo fun _ h => mul_nonneg h.1.le (sq_nonneg _))
private lemma w4_cb {g : ℂ → ℂ} {r M : ℝ} (hm : Measurable g) (hb : ∀ w ∈ ball 0 r, ‖g w‖ ≤ M) (m :
    ℤ) : Measurable (w4_cf g m) ∧ ∀ x ∈ Ioo 0 r, ‖w4_cf g m x‖ ≤ M := ⟨measurable_const.mul
  (by simp_rw [integral_of_le w4_p2.le]; exact (((w4_ec.comp
    (continuous_const.mul continuous_snd)).measurable.mul (hm.comp w4_pc.measurable)
      ).stronglyMeasurable.integral_prod_right').measurable), fun x h => by
    rw [w4_cf, norm_mul, norm_inv, Complex.norm_of_nonneg w4_p2.le]
    exact (w4_ml (inv_nonneg.mpr w4_p2.le) (intervalIntegral.norm_integral_le_of_norm_le_const
      fun t _ => by simpa only [norm_mul, w4_en, one_mul] using hb _ (w4_pb h.1.le h.2 t))).trans_eq
        (by rw [sub_zero, abs_of_pos w4_p2, mul_comm M, inv_mul_cancel_left₀ w4_p2.ne'])⟩
private lemma w4_ii {C x : ℝ} {g : ℂ → ℂ} (gm : Measurable g) (gb : ∀ t, ‖g (w4_pe x t)‖ ≤ C) (m :
    ℤ) : IntervalIntegrable (fun t => w4_ei (-m * t) * g (w4_pe x t)) volume 0 (2 * π) :=
  intervalIntegrable_iff.mpr (w4_iO measurableSet_uIoc measure_Ioc_lt_top.ne ((w4_ec.comp
    (continuous_const.mul continuous_id)).measurable.mul (gm.comp (continuous_const.mul
      w4_ec).measurable))
    fun t _ => by simpa only [norm_mul, w4_en, one_mul] using gb t)
private lemma w4_ps {H : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hm : Measurable H) (hb : ∀ w ∈ ball 0 R, ‖H
    w‖ ≤ M) : HasSum (w4_ur R H) (∫ w in ball 0 R, ‖H w‖ ^ 2) := by
  set B := max 0 M; have b' w (h : w ∈ ball 0 R) := (hb w h).trans (le_max_right 0 M)
  let g w := ‖H w‖ ^ 2; have gm := hm.norm.pow_const 2
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target, ← integral_indicator (measurableSet_Ioi.prod
    measurableSet_Ioo), show (Ioi (0 : ℝ) ×ˢ Ioo (-π) π).indicator (fun p => p.1 • (ball 0
    R).indicator g (Complex.polarCoord.symm p)) = (Ioo 0 R ×ˢ Ioo (-π) π).indicator
      fun p => p.1 * g (w4_pe p.1 p.2)
      from funext fun ⟨x, t⟩ => by
        have e : (Complex.polarCoord.symm (x, t) : ℂ) = w4_pe x t := by
          rw [Complex.polarCoord_symm_apply, w4_pe, w4_ei, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
        by_cases h : 0 < x
        · simp only [indicator, mem_prod, mem_Ioi, mem_Ioo, mem_ball_zero_iff, e, w4_pe, norm_mul,
            Complex.norm_of_nonneg h.le, w4_en, mul_one, h, true_and]
          by_cases a : x < R <;> by_cases b : -π < t ∧ t < π <;> simp [a, b]
        · simp [indicator, h],
    integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), Measure.volume_eq_prod,
    (setIntegral_prod (fun p : ℝ × ℝ => p.1 * g (w4_pe p.1 p.2)) (w4_iO (measurableSet_Ioo.prod
      measurableSet_Ioo) ((Measure.prod_prod _ _ : (volume : Measure (ℝ × ℝ)) _ = _) ▸
      ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne) (measurable_fst.mul (gm.comp
      w4_pc.measurable)) fun ⟨x, t⟩ ⟨h, _⟩ => (Real.norm_of_nonneg (mul_nonneg h.1.le (sq_nonneg
      _))).trans_le (mul_le_mul h.2.le (w4_sq (norm_nonneg _) (b' _ (w4_pb h.1.le h.2 t)))
      (sq_nonneg _) hR.le))),
    setIntegral_congr_fun measurableSet_Ioo fun x _ => show _ = x * ∫ t in 0..2 * π, g (w4_pe x t)
      by
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← integral_of_le (neg_le_self pi_pos.le)]
        congr 1; simpa only [show -π + 2 * π = π by ring1, zero_add] using
          (show Function.Periodic (fun t => g (w4_pe x t)) (2 * π) from fun t => by
            simpa only [w4_pe, w4_ea, Int.cast_one, one_mul, mul_one] using
              congrArg (fun z => g (x * (w4_ei t * z))) (w4_ep 1)).intervalIntegral_add_eq (-π) 0]
  have cb := w4_cb hm b'; let fn (k : ℤ) (x : ℝ) := 2 * π * (x * ‖w4_cf H k x‖ ^ 2)
  have nn k x (h : x ∈ Ioo 0 R) : 0 ≤ fn k x := mul_nonneg w4_p2.le (mul_nonneg h.1.le (sq_nonneg
    _))
  have rn x (h : x ∈ Ioo 0 R) : 0 ≤ x * ∫ t in 0..2 * π, g (w4_pe x t) := mul_nonneg h.1.le
    (intervalIntegral.integral_nonneg w4_p2.le fun _ _ => sq_nonneg _)
  have lr {f : ℝ → ℝ} (i : IntegrableOn f (Ioo 0 R)) (n : ∀ x ∈ Ioo 0 R, 0 ≤ f x) :=
    (ofReal_integral_eq_lintegral_ofReal i (ae_restrict_of_forall_mem measurableSet_Ioo n)).symm
  have li := lintegral_tsum (μ := volume.restrict (Ioo 0 R)) (f := fun k x => .ofReal (fn k x)) fun
    k => (measurable_const.mul (measurable_id'.mul ((cb k).1.norm.pow_const
    2))).ennreal_ofReal.aemeasurable
  rw [(setLIntegral_congr_fun measurableSet_Ioo fun x h => by
      have hp := (hasSum_sq_fourierCoeffOn (f := fun t => H (w4_pe x t)) w4_p2 (MemLp.of_bound
        (hm.comp (continuous_const.mul w4_ec).measurable).aestronglyMeasurable B (ae_of_all _
        fun t => b' _ (w4_pb h.1.le h.2 t)))).mul_left (x * (2 * π))
      simp only [smul_eq_mul, sub_zero] at hp; rw [mul_assoc, mul_inv_cancel_left₀ w4_p2.ne'] at hp
      have pt : HasSum (fn · x) _ := hp.congr_fun fun m => by
        rw [show fourierCoeffOn w4_p2 (fun t => H (w4_pe x t)) m = w4_cf H m x by
          simp only [fourierCoeffOn_eq_integral, w4_cf, w4_ei, sub_zero, real_smul, ofReal_inv,
            one_div, fourier_coe_apply]; congr 2; ext t; congr 2
          rw [div_eq_mul_inv]; push_cast
          linear_combination -m * t * I * mul_inv_cancel₀ (mod_cast w4_p2.ne' : (2 * π : ℂ) ≠ 0)]
        dsimp only [fn]; ring1
      exact (ENNReal.ofReal_tsum_of_nonneg (nn · x h) pt.summable).symm.trans (congrArg
        ENNReal.ofReal pt.tsum_eq)).trans (lr (w4_jO (f := fun x => x * ∫ t in 0..2 * π,
          g (w4_pe x t)) (by
      simp_rw [integral_of_le w4_p2.le]
      exact measurable_id'.mul ((gm.comp w4_pc.measurable
        ).stronglyMeasurable.integral_prod_right').measurable) fun x h =>
      by rw [norm_mul, Real.norm_of_nonneg h.1.le]; exact mul_le_mul h.2.le
           (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => (Real.norm_of_nonneg
             (sq_nonneg _)).trans_le (w4_sq (norm_nonneg _) (b' _ (w4_pb h.1.le h.2 t))))
           (norm_nonneg _) hR.le)
           rn)] at li
  simp_rw [show ∀ k, (∫⁻ x in Ioo 0 R, .ofReal (fn k x)) = .ofReal (w4_ur R H k) from
    fun k => (lr ((w4_ri hR (cb k).1 (cb
    k).2).const_mul _) (nn k)).trans (congrArg ENNReal.ofReal (integral_const_mul _ _))] at li
  have sm := (ENNReal.summable_toReal (li.symm.trans_lt ENNReal.ofReal_lt_top).ne).congr fun k =>
    ENNReal.toReal_ofReal (w4_un R H k)
  have ts := congrArg ENNReal.toReal ((ENNReal.ofReal_tsum_of_nonneg (w4_un R H) sm).trans li.symm)
  rw [ENNReal.toReal_ofReal (tsum_nonneg (w4_un R H)), ENNReal.toReal_ofReal (setIntegral_nonneg
    measurableSet_Ioo rn)] at ts; exact ts ▸ sm.hasSum
private lemma w4_mg {c f g : ℝ → ℂ} {r M : ℝ} (hr : 0 < r) (m : ℤ) (cc : Continuous c) (fc :
    Measurable f ∧ ∀ x ∈ Ioo 0 r, ‖f x‖ ≤ M) (gc : Measurable g ∧ ∀ x ∈ Ioo 0 r, ‖g x‖ ≤ M) (hi : ∀
    t ∈ Icc 0 r, c t = ∫ u in Ioo 0 t, (f u + g u)) (ha : ∀ x ∈ Ioo 0 r, (m : ℂ) * c x = x * (f x -
    g x)) :
    let J h := ∫ x in Ioo 0 r, x * ‖h x‖ ^ 2
    (m ≠ 0 → J c ≤ 2 * r ^ 2 * J f + 2 * r ^ 2 * J g) ∧ (m ≤ 0 → J f ≤ J g) ∧ ∀ k : ℕ, m = k + 1 →
      (let a : ℂ := m * c r / r ^ (k + 1); J (fun x => f x - a * x ^ k) = J g ∧
        ‖a‖ ^ 2 * (r ^ (2 * k + 2) / (2 * (k + 1))) + J g = J f) := by
  intro J; have iG := w4_ri hr gc.1 gc.2; let cj := conjCLE.toContinuousLinearMap
  have gr {u v : ℝ → ℂ} {A} (kv : Measurable v) (bv : ∀ x ∈ Ioo 0 r, ‖v x‖ ≤ A) (ki : ∀ t ∈ Icc 0 r,
    u t = ∫ x in Ioo 0 t, (v x + g x)) (ka : ∀ x ∈ Ioo 0 r, (m : ℂ) * u x = x * (v x - g x)) : (m
      : ℝ) * ‖u r‖ ^ 2 = 2 * (J v - J g) := by
    let h x := v x + g x; have hm : Measurable h := kv.add gc.1
    have b' {x} (p : x ∈ Ioo 0 r) := (norm_add_le_of_le (bv x p) (gc.2 x p)).trans (le_max_right 0
      _)
    let k x y := (star (h x) * h y).re; let K (p : ℝ × ℝ) := if p.1 < p.2 then k p.1 p.2 else 0
    have Km : Measurable K := (continuous_re.measurable.comp ((continuous_star.measurable.comp
      (hm.comp measurable_fst)).mul (hm.comp measurable_snd))).ite (measurableSet_lt measurable_fst
      measurable_snd) measurable_const
    have Kb p (q : p ∈ Ioo 0 r ×ˢ Ioo 0 r) : ‖K p‖ ≤ max 0 (A + M) ^ 2 := by
      dsimp only [K]; split_ifs; swap; · exact norm_zero.trans_le (sq_nonneg _)
      simpa only [k, Real.norm_eq_abs, sq] using (abs_re_le_norm _).trans ((norm_mul _ _).trans_le
        (mul_le_mul ((norm_star _).trans_le (b' q.1)) (b' q.2) (norm_nonneg _) (le_max_left _ _)))
    obtain ⟨wi, sw⟩ := w4_sw measurableSet_Ioo measure_Ioo_lt_top.ne Km Kb
    have hj := w4_jO hm fun _ => b'
    have r1 s y (w : s ⊆ Ioo 0 r) : (∫ x in s, k x y) = (star (∫ x in s, h x) * h y).re :=
      (reCLM.integral_comp_comm ((cj.integrable_comp (hj.mono_set w)).mul_const _)).trans
        (by rw [reCLM_apply, integral_mul_const, cj.integral_comp_comm (hj.mono_set w)]; rfl)
    rw [← integral_sub (w4_ri hr kv bv) iG, ← integral_const_mul, setIntegral_congr_fun
      measurableSet_Ioo fun y q => show _ = 2 * ((m : ℝ) * ∫ x in Ioo 0 r, K (x, y)) by
        rw [show (∫ x in Ioo 0 r, K (x, y)) = (star (u y) * h y).re by
          change (∫ x in _, (Iio y).indicator (k · y) x) = _
          rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
            inter_comm, Ioo_inter_Iio, min_eq_right q.2.le, r1 _ y (Ioo_subset_Ioo_right q.2.le), ki
            y ⟨q.1.le, q.2.le⟩], ← re_ofReal_mul, ofReal_intCast, ← mul_assoc, ← star_intCast,
          ← star_mul, mul_comm (u y), ka y q]; simp [h, w4_ns]; ring1,
      integral_const_mul, integral_const_mul, ← mul_left_comm, two_mul, ki r ⟨hr.le, le_rfl⟩]
    congr 1; nth_rw 2 [← sw]; rw [← integral_add wi.integral_prod_right wi.integral_prod_left]
    symm
    exact (setIntegral_congr_fun measurableSet_Ioo fun y q => ((integral_add
      (w4_jO (f := fun x => K (x, y)) (Km.comp (measurable_id'.prodMk measurable_const)) fun _ p =>
        Kb _ ⟨p, q⟩) (w4_jO (f := fun x => K (y, x)) (Km.comp (measurable_const.prodMk
        measurable_id')) fun _ p => Kb _ ⟨q, p⟩)).symm.trans (setIntegral_congr_ae measurableSet_Ioo
      (mem_of_superset (compl_mem_ae_iff.mpr (measure_singleton y)) fun x (ne : x ≠ y) _ => by
        rcases lt_or_gt_of_ne ne with l | l <;> simp only [K, k, if_pos l, if_neg l.asymm,
          star_def, mul_re, conj_re, conj_im] <;> ring1))).trans (r1 _ y Subset.rfl)).trans
      ((reCLM.integral_comp_comm (hj.const_mul _)).trans
        (by rw [reCLM_apply, integral_const_mul, star_def, conj_mul', ← ofReal_pow, ofReal_re]))
  have g0 := gr fc.1 fc.2 hi ha
  refine ⟨fun m0 => w4_il measurableSet_Ioo ((continuousOn_id.mul (cc.continuousOn.norm.pow
    2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self) (w4_ri hr fc.1 fc.2) iG _ _
    fun x q => by
      have e := congrArg (‖·‖ ^ 2) (ha x q)
      simp only [norm_mul, mul_pow, norm_intCast, sq_abs, Complex.norm_of_nonneg q.1.le] at e
      exact (w4_ml q.1.le ((le_mul_of_one_le_left (sq_nonneg _)
        (sq_abs (m : ℝ) ▸ (one_pow 2 : (1 : ℝ) ^ 2 = 1) ▸
        w4_sq zero_le_one (mod_cast Int.one_le_abs m0))).trans (e.trans_le (mul_le_mul (w4_sq q.1.le
        q.2.le) (w4_s2 _ _) (sq_nonneg _) (sq_nonneg r))))).trans_eq (by ring1),
    fun m0 => by
      linarith only [g0, mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr m0) (sq_nonneg ‖c r‖)],
    fun k hk => ?_⟩
  intro a; have mR : (m : ℝ) = k + 1 := by push_cast [hk]; rfl
  have mp := mR ▸ k.cast_add_one_pos; have mn : (m : ℂ) ≠ 0 := mod_cast mp.ne'
  have g1 := gr (u := fun t => c t - a * t ^ (k + 1) / m) (v := fun x => f x - a * x ^ k)
    (fc.1.sub (w4_pm a k)) (fun x q
    => norm_sub_le_of_le (fc.2 x q) (w4_pk a k x q)) (fun t ht => by
      simp_rw [sub_add_eq_add_sub]; rw [integral_sub ((w4_jO (f := fun x => f x + g x) (fc.1.add
        gc.1)
        fun x q => norm_add_le_of_le (fc.2 x q) (gc.2 x q)).mono_set (Ioo_subset_Ioo_right ht.2))
        (w4_jO (w4_pm a k) (w4_pk a k)), ← hi t ht, integral_const_mul,
        show (∫ x in Ioo 0 t, (x : ℂ) ^ k) = ↑(∫ x in Ioo 0 t, x ^ k) by
          simp_rw [← ofReal_pow]; exact integral_ofReal,
        w4_ip ht.1 k, ← ofReal_intCast, mR]; push_cast; rw [mul_div_assoc])
    fun x q => by rw [mul_sub, ha x q, mul_div_cancel₀ _ mn, pow_succ]; ring1
  rw [show a * (r : ℂ) ^ (k + 1) / m = c r by
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (ofReal_ne_zero.mpr hr.ne')), mul_div_cancel_left₀ _ mn],
      sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at g1
  refine ⟨by linarith only [g1], ?_⟩
  have e : 2 * (‖a‖ ^ 2 * (r ^ (2 * k + 2) / (2 * (k + 1)))) = (m : ℝ) * ‖c r‖ ^ 2 := by
    simp only [a, norm_div, norm_mul, norm_pow, norm_intCast, abs_of_pos mp, div_pow, mul_pow,
      Complex.norm_of_nonneg hr.le, ← mR, show 2 * k + 2 = (k + 1) * 2 by ring1, pow_mul]
    rw [← pow_mul, div_mul_div_cancel₀ (pow_ne_zero _ hr.ne'), ← mul_div_assoc, mul_div_mul_left _ _
      two_ne_zero, sq (m : ℝ), mul_assoc, mul_div_cancel_left₀ _ mp.ne']
  linarith only [g0, e]
private noncomputable def w4_sp (p : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨2 * p 0 / (1 + p 2), 2 * p 1
  / (1 + p 2)⟩
private noncomputable def w4_sc (z : ℂ) : ℝ := 1 + ‖z‖ ^ 2 / 4
private lemma w4_s1 (z : ℂ) : 1 ≤ w4_sc z := le_add_of_nonneg_right (by positivity)
private lemma w4_s0 (z : ℂ) : 0 < w4_sc z := zero_lt_one.trans_le (w4_s1 z)
private lemma w4_sr {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (p2 : -1 < p 2) : w4_sc (w4_sp p)
    = 2 / (1 + p 2) ∧ ∀ {q}, ‖q‖ = 1 → -1 < q 2 → ‖w4_sp p - w4_sp q‖ ^ 2 = w4_sc (w4_sp p) * w4_sc
      (w4_sp q) * ‖p - q‖ ^ 2 ∧ ∀ {r}, ‖r‖ = 1 → -1 < r 2 →
      (let a := w4_sp p; let b := w4_sp q; let c := w4_sp r
        let u := b - a; let v := c - a
        w4_sc a * w4_sc b * w4_sc c * tripleProduct p q r = (u.re * v.im - u.im * v.re) * (1 - ‖a‖ ^
          2 / 4) + ((‖b‖ ^ 2 - ‖a‖ ^ 2) * (a.re * v.im - a.im * v.re) - (‖c‖ ^ 2 - ‖a‖ ^ 2) * (a.re
          * u.im - a.im * u.re)) / 4) := by
  have us {x : EuclideanSpace ℝ (Fin 3)} (h : ‖x‖ = 1) : x 0 ^ 2 + x 1 ^ 2 = 1 - x 2 ^ 2 := by
    have q := EuclideanSpace.norm_eq x ▸ h
    rw [sqrt_eq_one, Fin.sum_univ_three] at q; simp only [Real.norm_eq_abs, sq_abs] at q
    linarith only [q]
  have cf {x} (hx : ‖x‖ = 1) (dx : 1 + x 2 ≠ 0) : w4_sc (w4_sp x) = 2 / (1 + x 2) := by
    rw [w4_sc, w4_ns, w4_sp, div_pow, div_pow, ← add_div, div_right_comm, eq_div_iff dx]
    refine mul_right_cancel₀ dx ?_; rw [add_mul, add_mul, mul_assoc (_ / _), ← sq, div_mul_cancel₀ _
      (pow_ne_zero 2 dx)]; linear_combination us hx
  have dp := (neg_lt_iff_pos_add'.mp p2).ne'; refine ⟨cf hp dp, fun {q} hq q2 => ?_⟩
  have dq := (neg_lt_iff_pos_add'.mp q2).ne'
  refine ⟨by
    rw [cf hp dp, cf hq dq, w4_ns, EuclideanSpace.norm_eq, sq_sqrt (Finset.sum_nonneg
      fun _ _ => sq_nonneg _)]
    simp only [w4_sp, sub_re, sub_im, Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have d2 := mul_ne_zero dp dq
    rw [div_sub_div _ _ dp dq, div_sub_div _ _ dp dq, div_pow, div_pow, ← add_div, div_mul_div_comm,
      div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero 2 d2) d2]
    linear_combination 4 * ((1 + p 2) * (1 + q 2)) * ((1 + q 2) * (q 2 - p 2) * us hp + (1 + p 2) *
      (p 2 - q 2) * us hq), fun {r} hr r2 => ?_⟩
  intro a b c u v
  have dr := (neg_lt_iff_pos_add'.mp r2).ne'
  have iv {x} (h : ‖x‖ = 1) (d : 1 + x 2 ≠ 0) : w4_sc (w4_sp x) • x =
      WithLp.toLp 2 ![(w4_sp x).re, (w4_sp x).im, 2 - w4_sc (w4_sp x)] := by
    ext i; rw [PiLp.smul_apply, smul_eq_mul, cf h d]
    fin_cases i <;> dsimp [w4_sp] <;> first | ring1 | linarith only [div_mul_cancel₀ (2 : ℝ) d]
  rw [show w4_sc a * w4_sc b * w4_sc c * tripleProduct p q r =
      tripleProduct (w4_sc a • p) (w4_sc b • q) (w4_sc c • r) by simp [tripleProduct]; ring1,
    iv hp dp, iv hq dq, iv hr dr]; simp [a, b, c, u, v, tripleProduct, w4_sc, w4_ns]; ring1
private def w4_uc (x : EuclideanSpace ℝ (Fin 3)) : Prop := ‖x‖ = 1 ∧ -1 < x 2 ∧ ‖w4_sp x‖ ≤ 1 / 50
private lemma w4_st {p q r : EuclideanSpace ℝ (Fin 3)} (hp : w4_uc p) (hq : w4_uc q) (hr : w4_uc r)
    (tp : 0 < tripleProduct p q r) {s l : ℝ} (hs : 0 < s) (hl : 1 ≤ l) {f g : ℂ} (hu : (f + g) * s =
    w4_sp q - w4_sp p) (hv : (f * w4_om + g * star w4_om) * s = w4_sp r - w4_sp p) : (‖f‖ - l) ^ 2 +
    ‖g‖ ^ 2 ≤ 101 * ((‖w4_sp q - w4_sp p‖ / s - l) ^ 2 + (‖w4_sp r - w4_sp p‖ / s - l) ^ 2 + (‖w4_sp
      r - w4_sp q‖ / s - l) ^ 2) := by
  set a := w4_sp p; set u := w4_sp q - a; set v := w4_sp r - a; set w := w4_sp r - w4_sp q
  set x := ‖u‖ / s; set y := ‖v‖ / s; set k := ‖w‖ / s; set A := ‖f‖; set B := ‖g‖
  have h3 := w4_s3.2; obtain ⟨o1, o2, on1⟩ := w4_on; set z := f * star g
  have ec (o e : ℂ) (he : (f * o + g * star o) * s = e) (cd : o.re ^ 2 + o.im ^ 2 = 1) : (‖e‖ / s) ^
      2 = A ^ 2 + B ^ 2 + 2 * (o.re ^ 2 - o.im ^ 2) * z.re - 4 * o.re * o.im * z.im := by
    rw [← he, norm_mul, Complex.norm_of_nonneg hs.le, mul_div_cancel_right₀ _ hs.ne', w4_ns]
    simp only [z, A, B, w4_ns, add_re, add_im, mul_re, mul_im, star_def, conj_re, conj_im]
    linear_combination (f.re ^ 2 + f.im ^ 2 + g.re ^ 2 + g.im ^ 2) * cd
  have e0 : x ^ 2 = A ^ 2 + B ^ 2 + 2 * z.re := (ec 1 u
    (by simpa using hu) (by simp)).trans (by simp only [one_re, one_im]; ring1)
  have e1 : y ^ 2 = A ^ 2 + B ^ 2 - z.re - √3 * z.im := (ec w4_om v hv
    (by rw [← w4_ns, on1, one_pow])).trans (by rw [o1, o2, div_pow, div_pow, h3]; ring1)
  have e2 : k ^ 2 = A ^ 2 + B ^ 2 - z.re + √3 * z.im := (ec (w4_om - 1) w
    (by rw [show w = v - u by dsimp [w, v, u]; abel, ← hv, ← hu, star_sub, star_one]; ring1)
    (by simp only [sub_re, sub_im, one_re, one_im, o1, o2, sub_zero, div_pow, h3]; norm_num1)).trans
    (by simp only [sub_re, sub_im, one_re, one_im, o1, o2, sub_zero, div_pow, h3]; ring1)
  have fg : 3 * (A ^ 2 + B ^ 2) = x ^ 2 + y ^ 2 + k ^ 2 := by rw [e0, e1, e2]; ring1
  have lp := zero_lt_one.trans_le hl; have l2 := sq_pos_of_pos lp
  set S := (x - l) ^ 2 + (y - l) ^ 2 + (k - l) ^ 2; by_cases lw : S ≤ 3 / 100 * l ^ 2
  · have q4 : 3 * (A ^ 2 + B ^ 2 - l ^ 2) ^ 2 + 6 * (A ^ 2 * B ^ 2) = (x ^ 2 - l ^ 2) ^ 2 + (y ^ 2 -
        l ^ 2) ^ 2 + (k ^ 2 - l ^ 2) ^ 2 := by
      rw [e0, e1, e2]; linear_combination -2 * z.im ^ 2 * h3 - 6 *
        (by rw [← w4_ns, norm_mul, norm_star, mul_pow] : z.re ^ 2 + z.im ^ 2 = A ^ 2 * B ^ 2)
    have qb {L} (h : (L - l) ^ 2 ≤ S) : 16 / 25 * l ^ 2 ≤ L ^ 2 ∧ L ≤ 6 / 5 * l ∧ (L ^ 2 - l ^ 2) ^
        2 ≤ 5 * l ^ 2 * (L - l) ^ 2 := by
      obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' (by rw [div_pow]; linarith only [h, lw, l2] : (L - l) ^
        2 ≤ (l / 5) ^ 2) (by linarith only [lp])
      have s1 := w4_sq (by linarith only [lp]) (by linarith only [h1] : 4 / 5 * l ≤ L)
      have s2 := w4_sq (by linarith only [h1, lp]) (by linarith only [h2] : L + l ≤ 11 / 5 * l)
      rw [mul_pow] at s1 s2; refine ⟨by linarith only [s1], by linarith only [h2], ?_⟩
      rw [show (L ^ 2 - l ^ 2) ^ 2 = (L + l) ^ 2 * (L - l) ^ 2 by ring1]
      exact w4_mr (sq_nonneg _) (by linarith only [s2, l2])
    have n0 := sq_nonneg (x - l); have n1 := sq_nonneg (y - l); have n2 := sq_nonneg (k - l)
    obtain ⟨u1, u3, u4⟩ := qb (L := x) (by dsimp [S]; linarith only [n1, n2])
    obtain ⟨v1, v3, v4⟩ := qb (L := y) (by dsimp [S]; linarith only [n0, n2])
    obtain ⟨w1, _, w4⟩ := qb (L := k) (by dsimp [S]; linarith only [n0, n1])
    have qs : 3 * (A ^ 2 + B ^ 2 - l ^ 2) ^ 2 + 6 * (A ^ 2 * B ^ 2) ≤ 5 * (l ^ 2 * S) := by
      dsimp [S]; linarith only [q4, u4, v4, w4]
    have s8 : 16 / 25 * l ^ 2 ≤ A ^ 2 + B ^ 2 := by linarith only [fg, u1, v1, w1]
    have BA : B ^ 2 ≤ A ^ 2 := by
      set D := A ^ 2 - B ^ 2; by_contra np; have Dn := sub_nonpos.mpr (lt_of_not_ge np).le
      have hD : l ^ 2 / 2 ≤ -D := abs_of_nonpos Dn ▸ w4_ls (abs_nonneg D) (by
        have ab := w4_sq (mul_nonneg (by norm_num1) l2.le) s8; rw [mul_pow, ← pow_mul] at ab
        rw [sq_abs, div_pow, ← pow_mul, show D ^ 2 = (A ^ 2 + B ^ 2) ^ 2 - 4 * (A ^ 2 * B ^ 2) by
          ring1]
        linarith only [ab, qs, (w4_ml l2.le lw).trans_eq (by ring1 : _ = 3 / 100 * l ^ 4),
          sq_nonneg (A ^ 2 + B ^ 2 - l ^ 2), pow_nonneg lp.le 4])
      have ls := mul_pos lp hs
      have tm (b c : ℂ) (hb : ‖b‖ ≤ 1 / 50) (b1 : ‖b - a‖ / s ≤ 6 / 5 * l) (c1 : ‖c‖ / s ≤ 6 / 5 *
        l) : |(‖b‖ ^ 2 - ‖a‖ ^ 2) * (a.re * c.im - a.im * c.re)| ≤ (l * s) ^ 2 / 800 := by
        rw [abs_mul, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
          show a.re * c.im - a.im * c.re = (star a * c).im by
            simp only [star_def, mul_im, conj_re, conj_im]; ring1]
        exact (mul_le_mul (mul_le_mul (by linarith only [hb, hp.2.2] : ‖b‖ + ‖a‖ ≤ 1 / 25)
          ((abs_norm_sub_norm_le _ _).trans ((div_le_iff₀ hs).mp b1)) (abs_nonneg _) (by norm_num1))
          ((abs_im_le_norm _).trans ((norm_mul _ _).trans_le (norm_star a ▸ mul_le_mul hp.2.2
            ((div_le_iff₀ hs).mp c1) (norm_nonneg _) (by norm_num1)))) (abs_nonneg _)
          (by linarith only [ls])).trans (by rw [mul_pow]; linarith only [sq_pos_of_pos ls])
      have ps := mul_pos (mul_pos (mul_pos (w4_s0 a) (w4_s0 (w4_sp q))) (w4_s0 (w4_sp r))) tp
      rw [((w4_sr hp.1 hp.2.1).2 hq.1 hq.2.1).2 hr.1 hr.2.1,
        show u.re * v.im - u.im * v.re = D * s ^ 2 * (√3 / 2) by
        rw [← hu, ← hv]; simp only [D, A, B, w4_ns, add_re, add_im, mul_re, mul_im, star_def,
          conj_re, conj_im, ofReal_re, ofReal_im, o1, o2]; ring1, mul_assoc (D * _)] at ps
      have c3 : 3 / 4 ≤ √3 / 2 * (1 - ‖a‖ ^ 2 / 4) := by
        linarith only [w4_ls w4_s3.1.le (by rw [h3]; norm_num1 : (8 / 5 : ℝ) ^ 2 ≤ _),
          w4_ml w4_s3.1.le (w4_sq (norm_nonneg a) hp.2.2), w4_s3.1]
      linarith only [ps, mul_le_mul_of_nonpos_left c3 (mul_nonpos_of_nonpos_of_nonneg Dn
        (sq_nonneg s)), w4_mr (sq_nonneg s) hD, (by ring1 : l ^ 2 * s ^ 2 = (l * s) ^ 2),
        (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add (tm _ v hq.2.2 u3 v3)
          (tm _ u hr.2.2 v3 u3))), sq_pos_of_pos ls]
    refine le_of_mul_le_mul_left (a := l ^ 2) ?_ l2; rw [mul_add, mul_left_comm (l ^ 2) 101]
    have al := (w4_mr (sq_nonneg (A - l)) (w4_sq lp.le (le_add_of_nonneg_left (norm_nonneg
      f)))).trans
      (by linarith only [sq_nonneg (A ^ 2 + 2 * B ^ 2 - l ^ 2), w4_mr (sq_nonneg B) BA] : _ ≤ 2 * (A
        ^ 2 + B ^ 2 - l ^ 2) ^ 2 + 2 * (A ^ 2 * B ^ 2))
    linarith only [qs, al, w4_mr (sq_nonneg B) (by linarith only [s8, BA] : 8 / 25 * l ^ 2 ≤ A ^ 2),
      sq_nonneg (A ^ 2 + B ^ 2 - l ^ 2),
      mul_nonneg l2.le (add_nonneg (add_nonneg n0 n1) n2)]
  · change (A - l) ^ 2 + B ^ 2 ≤ 101 * S; dsimp [S] at lw ⊢
    linarith only [fg, lt_of_not_ge lw, sq_nonneg (x - 2 * l), sq_nonneg (y - 2 * l), sq_nonneg (k -
      2 * l), mul_nonneg (norm_nonneg f) lp.le, l2]
private lemma w4_ms {t r B : ℝ} (hr : 0 < r) (tr : t ≤ r) {f : ℝ → ℂ} (fm : Measurable f) (fb : ∀ x
    ∈ Ioo 0 r, ‖f x‖ ≤ B) : 2 * π * (∫ x
    in Ioo 0 t, x * ‖f x‖ ^ 2) ≤ 2 * π * ∫ x in Ioo 0 r, x * ‖f x‖ ^ 2 := w4_ml w4_p2.le
  (setIntegral_mono_set (w4_ri hr fm fb) (ae_restrict_of_forall_mem measurableSet_Ioo
    fun _ h => mul_nonneg h.1.le (sq_nonneg _)) (ae_of_all _ (Ioo_subset_Ioo_right tr)))
private lemma w4_da {t r e B : ℝ} (hr : 0 < r) (he : 0 < e) (ht : 0 < t) (tr : t ≤ r) {f : ℝ → ℂ} (b
    : ℂ) (k : ℕ) (fm : Measurable f) (fb : ∀ x ∈ Ioo 0 r, ‖f x‖ ≤ B) :
    let D := π * t ^ 2 * (‖b‖ ^ 2 * t ^ (2 * k) / (k + 1))
    |2 * π * (∫ x in Ioo 0 t, x * ‖f x‖ ^ 2) - D| ≤ e * D + (e⁻¹ + 1) * (2 * π * ∫ x
      in Ioo 0 r, x * ‖f x - b * x ^ k‖ ^ 2) := by
  intro D; have e1 := add_nonneg (inv_nonneg.mpr he.le) zero_le_one
  have sb x q := norm_sub_le_of_le (fb x q) (w4_pk b k x q)
  have i1 := w4_ri ht fm fun x q => fb x ⟨q.1, q.2.trans_le tr⟩
  have i2 := w4_ri ht (w4_pm b k) (w4_pk b k)
  have eD : 2 * π * (∫ x in Ioo 0 t, x * ‖b * x ^ k‖ ^ 2) = D := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun x q => show _ = ‖b‖ ^ 2 * x ^ (2 * k + 1) by
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg q.1.le]; ring1, integral_const_mul,
      w4_ip ht.le, show 2 * k + 1 + 1 = 2 + 2 * k by omega, pow_add]; dsimp [D]; push_cast
    rw [show 2 * (k : ℝ) + 1 + 1 = 2 * (k + 1) by ring1, ← div_div]; ring1
  rw [← eD, ← mul_sub, abs_mul, abs_of_pos w4_p2, ← integral_sub i1 i2]
  exact ((w4_ml w4_p2.le (abs_integral_le_integral_abs.trans (w4_il measurableSet_Ioo (i1.sub
    i2).norm i2 ((w4_ri hr (fm.sub (w4_pm b k)) sb).mono_set (Ioo_subset_Ioo_right tr)) e (e⁻¹ + 1)
    fun x q => by
      dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos q.1]
      exact (w4_ml q.1.le ((w4_ad he).trans (add_le_add le_rfl (w4_ml e1 ((sq_abs _).symm.trans_le
        (w4_sq (abs_nonneg _) (abs_norm_sub_norm_le _ _))))))).trans_eq
        (by ring1)))).trans_eq (by
      rw [mul_add, ← mul_assoc, mul_comm (2 * π) e, mul_assoc e, eD, ← mul_assoc (2 * π),
        mul_comm (2 * π), mul_assoc (e⁻¹ + 1)]; rfl)).trans
    (add_le_add le_rfl (w4_ml e1 (w4_ms hr tr (fm.sub (w4_pm b k)) sb)))
private lemma w4_hs {f : ℕ → ℝ} (hf : Summable f) (j : ℕ) : HasSum
    (fun m : ℤ => if (j : ℤ) ≤ m then f m.toNat else 0) (∑' k, f (k + j)) :=
  (Function.Injective.hasSum_iff (g := fun k : ℕ => (k : ℤ) + j) (fun _ _ h =>
    Int.ofNat.inj (add_right_cancel h))
    fun m h => if_neg fun c => h ⟨(m - j).toNat, by dsimp only; omega⟩).mp
    ((hf.comp_injective (add_left_injective j)).hasSum.congr_fun fun k => by
      dsimp only [Function.comp_apply]; rw [if_pos (by omega)]; exact congrArg f (by omega))
private lemma w4_dq {d : ℕ → ℝ} (dn : ∀ k, 0 ≤ d k) (ds : Summable d) {q : ℝ} (u : 0 ≤ q) (v : q ≤
    1) : Summable fun k => d k * q ^ k := ds.of_nonneg_of_le (fun k => mul_nonneg (dn k) (pow_nonneg
    u k)) fun k => mul_le_of_le_one_right (dn k) (pow_le_one₀ u v)
private lemma w4_hn (a b : ℤ) : (hexNorm (a, b) : ℤ) = max |a| (max |b| |a - b|) := by
  unfold hexNorm; simp only [abs_eq_max_neg]; split_ifs with g
  · rcases mul_nonneg_iff.mp g with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rcases mul_neg_iff.mp (lt_of_not_ge g) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
private lemma w4_mb {R : ℕ} {u : ℤ × ℤ} : u ∈ hexBall R ↔ hexNorm u ≤ R := by
  simp only [hexBall, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h; have q := w4_hn u.1 u.2 ▸ Int.ofNat_le.mpr h
  simp only [max_le_iff, abs_le] at q; exact ⟨q.1, q.2.1⟩
private lemma w4_aj (a b : ℤ) : HexAdj (a + 1, b) (a, b) ∧ HexAdj (a, b + 1) (a, b) ∧ HexAdj (a + 1,
    b + 1) (a, b) ∧ HexAdj (a + 1, b + 1) (a + 1, b) ∧ HexAdj (a + 1, b + 1) (a, b + 1) := by
  simp only [HexAdj, sub_self, sub_add_cancel_left]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma w4_js {u v : ℤ × ℤ} (h : HexAdj u v) : HexAdj v u := by
  simpa only [HexAdj, ← neg_sub v.1, ← neg_sub v.2, hexNorm, neg_mul_neg, Int.natAbs_neg] using h
private lemma w4_mf : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable' fun n =>
  (ext fun _ => Int.floor_eq_iff : Int.floor ⁻¹' {n} = Ico (n : ℝ) (n + 1)) ▸ measurableSet_Ico
private noncomputable def w4_lc (s : ℝ) (w : ℂ) : ℝ × ℝ := (w.re / s + w.im / (√3 * s), 2 * w.im /
  (√3 * s))
private lemma w4_li {s : ℝ} (hs : 0 < s) (w : ℂ) : w.re = ((w4_lc s w).1 - (w4_lc s w).2 / 2) * s ∧
    w.im = (w4_lc s w).2 * (√3 * s / 2) :=
  ⟨by dsimp only [w4_lc]; rw [div_right_comm, mul_div_cancel_left₀ _ two_ne_zero,
        add_sub_cancel_right, div_mul_cancel₀ _ hs.ne'],
   by dsimp only [w4_lc]; rw [← mul_div_assoc, div_mul_cancel₀ _ (mul_pos w4_s3.1 hs).ne',
        mul_div_cancel_left₀ _ two_ne_zero]⟩
private lemma w4_lk (s : ℝ) : Continuous (w4_lc s) := ((continuous_re.div_const _).add
  (continuous_im.div_const _)).prodMk ((continuous_const.mul continuous_im).div_const _)
private def w4_cr (a b : ℤ) : Finset (ℤ × ℤ) := {(a, b), (a + 1, b), (a, b + 1), (a + 1, b + 1)}
private noncomputable def w4_bZ (z : ℤ × ℤ → ℂ) (a b : ℤ) (c : ℝ × ℝ) : ℂ :=
  let x := c.1 - a; let y := c.2 - b
  (1 - max x y : ℝ) * z (a, b) + (max 0 (x - y) : ℝ) * z (a + 1, b) + (max 0 (y - x) : ℝ) * z (a, b
    + 1) + (min x y : ℝ) * z (a + 1, b + 1)
private noncomputable def w4_pZ (s : ℝ) (z : ℤ × ℤ → ℂ) (w : ℂ) : ℂ := w4_bZ z ⌊(w4_lc s w).1⌋
  ⌊(w4_lc s w).2⌋ (w4_lc s w)
private lemma w4_qc (s : ℝ) (z : ℤ × ℤ → ℂ) (w q : ℂ) {B : ℝ} (hb : ∀ u ∈ w4_cr ⌊(w4_lc s w).1⌋
    ⌊(w4_lc s w).2⌋, ‖z u - q‖ ≤ B) : ‖w4_pZ s z w - q‖ ≤ B := by
  set a := ⌊(w4_lc s w).1⌋; set b := ⌊(w4_lc s w).2⌋
  have f {r : ℝ} {u} (h : 0 ≤ r) (m : u ∈ w4_cr a b) : ‖(r : ℂ) * (z u - q)‖ ≤ r * B := by
    rw [norm_mul, Complex.norm_of_nonneg h]; exact w4_ml h (hb u m)
  have cv {u v : ℝ} {p} (h1 : v ≤ u) (h2 : u ≤ 1) (h3 : 0 ≤ v) (m : p ∈ w4_cr a b) : ‖(1 - u : ℝ) *
    z (a, b) + (u - v : ℝ) * z p + (v : ℝ) * z (a + 1, b + 1) - q‖ ≤ B :=
    (by push_cast; ring1 : (1 - u : ℝ) * z (a, b) + (u - v : ℝ) * z p +
      (v : ℝ) * z (a + 1, b + 1) - q = (1 - u : ℝ) * (z (a, b) - q) + (u - v : ℝ) * (z p - q) + (v :
        ℝ) * (z (a + 1, b + 1) - q)) ▸ (norm_add_le_of_le (norm_add_le_of_le (f (sub_nonneg.mpr h2)
      (by simp [w4_cr])) (f (sub_nonneg.mpr h1) m))
      (f h3 (by simp [w4_cr]))).trans_eq (by ring1)
  have l (x : ℝ) : x - ⌊x⌋ ≤ 1 ∧ 0 ≤ x - ⌊x⌋ := ⟨sub_le_iff_le_add'.mpr (Int.lt_floor_add_one x).le,
    sub_nonneg.mpr (Int.floor_le x)⟩
  change ‖w4_bZ z a b _ - q‖ ≤ B; dsimp only [w4_bZ]
  rcases le_total ((w4_lc s w).2 - b) ((w4_lc s w).1 - a) with h | h
  · simpa only [max_eq_left h, min_eq_right h, max_eq_right (sub_nonneg.mpr h), max_eq_left
      (sub_nonpos.mpr h), ofReal_zero, zero_mul, add_zero] using cv h (l _).1 (l _).2
      (by simp [w4_cr])
  · simpa only [max_eq_right h, min_eq_left h, max_eq_left (sub_nonpos.mpr h), max_eq_right
      (sub_nonneg.mpr h), ofReal_zero, zero_mul, add_zero] using cv h (l _).1 (l _).2
      (by simp [w4_cr])
private lemma w4_Zc (s : ℝ) (z : ℤ × ℤ → ℂ) : Continuous (w4_pZ s z) := by
  let g (c : ℝ × ℝ) := w4_bZ z ⌊c.1⌋ ⌊c.2⌋ c
  let Q (p : ℤ × ℤ) : Set (ℝ × ℝ) := Icc (p.1 : ℝ) (p.1 + 1) ×ˢ Icc (p.2 : ℝ) (p.2 + 1)
  have fi x : x ∈ Icc (⌊x⌋ : ℝ) (⌊x⌋ + 1) := ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  have bd (f : ℤ × ℤ → ℂ) (a b : ℤ) {u v : ℝ} (hu : u ∈ Icc (a : ℝ) (a + 1)) (hv : v ∈ Icc (b : ℝ)
      (b + 1)) : w4_bZ f a b (u, v) = w4_bZ f ⌊u⌋ b (u, v) := by
    rcases eq_or_lt_of_le hu.2 with rfl | l; swap; · rw [Int.floor_eq_iff.mpr ⟨hu.1, l⟩]
    have y0 := sub_nonneg.mpr hv.1; have y1 := sub_le_iff_le_add'.mpr hv.2
    simp only [show ⌊(a : ℝ) + 1⌋ = a + 1 from mod_cast Int.floor_intCast (a + 1), w4_bZ,
      Int.cast_add, Int.cast_one, add_sub_cancel_left, sub_self, zero_sub, max_eq_left y1,
      min_eq_right y1, max_eq_right (sub_nonneg.mpr y1), max_eq_left (sub_nonpos.mpr y1),
      max_eq_right y0, min_eq_left y0, max_eq_left (neg_nonpos.mpr y0), sub_zero]; push_cast; ring1
  have sw (f : ℤ × ℤ → ℂ) a b u v : w4_bZ f a b (u, v) = w4_bZ (f ∘ Prod.swap) b a (v, u) := by
    simp only [w4_bZ, Function.comp_apply, Prod.swap, max_comm (v - b), min_comm (v - b)]; ring1
  refine Continuous.comp (g := g) (continuous_iff_continuousAt.mpr fun c => ?_) (w4_lk s)
  let F := Finset.Icc (⌊c.1⌋ - 1) ⌊c.1⌋ ×ˢ Finset.Icc (⌊c.2⌋ - 1) ⌊c.2⌋
  have o x : x ∈ Ioo ((⌊x⌋ : ℝ) - 1) (⌊x⌋ + 1) := ⟨(sub_lt_self _ zero_lt_one).trans_le
    (Int.floor_le x), Int.lt_floor_add_one x⟩
  have m {x : ℝ} {y : ℤ} (h : x ∈ Ioo ((y : ℝ) - 1) (y + 1)) : ⌊x⌋ ∈ Finset.Icc (y - 1) y :=
    Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (mod_cast h.1.le), Int.lt_add_one_iff.mp (Int.floor_lt.mpr
    (mod_cast h.2))⟩
  exact (show ContinuousOn g (⋃ p ∈ F, Q p) from continuousOn_iff_isClosed.mpr fun t ht => ⟨⋃ p ∈ F,
    g ⁻¹' t ∩ Q p, F.finite_toSet.isClosed_biUnion fun p _ =>
      let ⟨u, hu, e⟩ := continuousOn_iff_isClosed.mp ((show Continuous (w4_bZ z p.1 p.2) by
        unfold w4_bZ; dsimp only; fun_prop).continuousOn.congr fun ⟨u, v⟩ h =>
        ((bd z p.1 p.2 h.1 h.2).trans ((sw z _ p.2 u v).trans ((bd _ p.2 ⌊u⌋ h.2 (fi u)).trans (sw _
          _ _ v u)))).symm) t ht
      e ▸ hu.inter (isClosed_Icc.prod isClosed_Icc),
    by ext; simp +contextual⟩).continuousAt
    (mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨o c.1, o c.2⟩) fun ⟨u, v⟩ h =>
      mem_iUnion₂.mpr ⟨(⌊u⌋, ⌊v⌋), Finset.mem_product.mpr ⟨m h.1, m h.2⟩, fi u, fi v⟩)
private noncomputable def w4_wD (k : Bool) (s : ℝ) (u v : ℂ) : ℂ :=
  let g : ℂ := if k then 1 else -1; ((√3 + g * I) * u + 2 * g * I * v) / (2 * √3 * s)
private noncomputable def w4_pF (k : Bool) (s : ℝ) (z : ℤ × ℤ → ℂ) (w : ℂ) : ℂ :=
  let c := w4_lc s w; let a := ⌊c.1⌋; let b := ⌊c.2⌋
  if c.2 - b ≤ c.1 - a then w4_wD k s (z (a + 1, b) - z (a, b)) (z (a + 1, b + 1) - z (a + 1, b))
  else w4_wD k s (z (a + 1, b + 1) - z (a, b + 1)) (z (a, b + 1) - z (a, b))
private lemma w4_wd {s : ℝ} (hs : 0 < s) (u v w : ℂ) :
    let F := w4_wD false s u v; let G := w4_wD true s u v
    ((w4_lc s w).1 : ℂ) * u + (w4_lc s w).2 * v = F * w + G * star w ∧ (F + G) * s = u ∧
    (F * w4_om + G * star w4_om) * s = u + v ∧
    (F * w4_om * w4_om + G * star w4_om * star w4_om) * s = v ∧
    ∀ k, ‖w4_wD k s u v‖ ≤ (‖u‖ + ‖v‖) / s := by
  intro F G; obtain ⟨s3, h3⟩ := w4_s3
  have m3 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr s3.ne')
  have dc := mul_ne_zero m3 (ofReal_ne_zero.mpr hs.ne')
  have df : F * (2 * √3 * s) = (√3 + -1 * I) * u + 2 * -1 * I * v := div_mul_cancel₀ _ dc
  have dt : G * (2 * √3 * s) = (√3 + 1 * I) * u + 2 * 1 * I * v := div_mul_cancel₀ _ dc
  have p0 : (F + G) * s = u := mul_right_cancel₀ m3 (by linear_combination df + dt)
  have p1 : (F * w4_om + G * star w4_om) * s = u + v := mul_right_cancel₀ m3 (by
    rw [show star w4_om = (1 - √3 * I) / 2 by simp [w4_om, sub_eq_add_neg], w4_om]
    linear_combination (1 + √3 * I) / 2 * df + (1 - √3 * I) / 2 * dt - (√3 * u + 2 * √3 * v) * I_sq)
  have e2 : w4_om * w4_om = w4_om - 1 := by
    rw [w4_om]; linear_combination ((√3 : ℂ) ^ 2 * I_sq - (mod_cast h3 : (√3 : ℂ) ^ 2 = 3)) / 4
  refine ⟨mul_right_cancel₀ dc ?_, p0, p1, by
    rw [mul_assoc F, e2, mul_assoc G, ← star_mul, e2, star_sub, star_one]
    linear_combination p1 - p0, fun k => ?_⟩
  · have e1 : w + star w = 2 * w.re := by rw [star_def, add_conj]; push_cast; rfl
    have e3 : (w - star w) * I = -2 * w.im := by
      rw [star_def, sub_conj, mul_assoc, I_mul_I]; push_cast; ring1
    rw [(w4_li hs w).1] at e1; rw [(w4_li hs w).2] at e3; push_cast at e1 e3
    linear_combination -w * df - star w * dt - √3 * u * e1 + (u + 2 * v) * e3
  · rw [w4_wD, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg s3.le,
    Complex.norm_of_nonneg hs.le, div_mul_eq_div_div]
    refine div_le_div_of_nonneg_right ((div_le_iff₀' (mul_pos zero_lt_two s3)).mpr (((norm_add_le _
      _).trans ?_).trans (w4_mr (add_nonneg (norm_nonneg u) (norm_nonneg v)) (le_mul_of_one_le_right
        zero_le_two (w4_ls s3.le (by rw [h3]; norm_num1 : (1 : ℝ) ^ 2 ≤ √3 ^ 2)))))) hs.le
    rw [mul_add]; cases k <;> simp only [↓reduceIte, Bool.false_eq_true, norm_mul,
      Complex.norm_ofNat, norm_I, norm_one, norm_neg, mul_one] <;> exact add_le_add (w4_mr
        (norm_nonneg u) (w4_ls zero_le_two (by norm_num [w4_ns, h3]))) le_rfl
private def w4_ng (s : ℝ) (w : ℂ) : Prop := ∀ n : ℤ, (w4_lc s w).1 ≠ n ∧ (w4_lc s w).2 ≠ n ∧ (w4_lc
  s w).1 - (w4_lc s w).2 ≠ n
private lemma w4_ft {f g : ℝ → ℂ} {s : Set ℝ} (hs : s.Finite) {a b : ℝ} : a ≤ b → ContinuousOn f
    (Icc a b) → (∀ x ∈ Ioo a b \ s, HasDerivAt f (g x) x) → IntervalIntegrable g volume a b → ∫ x
    in a..b, g x = f b - f a := by
  obtain ⟨B, rfl⟩ := hs.exists_finset_coe; clear hs
  induction B using Finset.induction_on generalizing a b with
  | empty => exact fun ab fc fd => intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab fc fun x
      h => fd x ⟨h, Finset.notMem_empty x⟩
  | insert c B _ ih =>
    refine fun ab fc fd fi => ?_
    have j {u v} (p : a ≤ u) (q : u ≤ v) (r : v ≤ b) (n : c ∉ Ioo u v) :=
      have k := fi.mono_set
        (by rw [uIcc_of_le q, uIcc_of_le ab]; exact Icc_subset_Icc p r)
      And.intro k (ih q (fc.mono (Icc_subset_Icc p r)) (fun x m => fd x
        ⟨Ioo_subset_Ioo p r m.1, fun e => (Finset.mem_insert.mp e).elim (fun h => n (h ▸ m.1))
          m.2⟩) k)
    exact if m : c ∈ Ioo a b then by
      have l := j le_rfl m.1.le m.2.le fun k => k.2.ne rfl
      have r := j m.1.le m.2.le le_rfl fun k => k.1.ne rfl
      rw [← intervalIntegral.integral_add_adjacent_intervals l.1 r.1, l.2, r.2, sub_add_sub_cancel']
    else (j le_rfl ab le_rfl m).2
private lemma w4_cn {s x : ℝ} (hs : 0 < s) (hx : 0 < x) : {t ∈ Icc 0 (2 * π) | ¬ w4_ng s (w4_pe x
    t)}.Finite := by
  have tf (a b : ℝ) (ab : (⟨a, -b⟩ : ℂ) ≠ 0) : {t ∈ Icc 0 (2 * π) | ∃ n : ℤ, (x * (⟨a, -b⟩ : ℂ) *
      w4_ei t).re = n}.Finite := by
    set d : ℂ := x * ⟨a, -b⟩; have dn := mul_ne_zero (ofReal_ne_zero.mpr hx.ne') ab
    refine ((finite_singleton (2 * π)).union ((Finset.Icc (-⌈‖d‖⌉) ⌈‖d‖⌉).finite_toSet.biUnion fun n
      _ => Finite.of_finite_image (f := w4_ei) (s := {t ∈ Ico 0 (2 * π) | d * w4_ei t ^ 2 - 2 * n *
      w4_ei t + star d = 0}) ?_ fun u hu v hv e => ?_)).subset fun t ⟨ht, n, r1⟩ => ?_
    · by_cases h : ∃ z, d * z ^ 2 - 2 * n * z + star d = 0; swap
      · exact finite_empty.subset fun _ ⟨_, ⟨_, w⟩, _⟩ => h ⟨_, w⟩
      obtain ⟨z, hz⟩ := h; exact ({z, 2 * n / d - z} : Set ℂ).toFinite.subset
        fun _ ⟨_, ⟨_, hw⟩, e⟩ => e ▸ or_iff_not_imp_left.mpr fun ne => eq_sub_iff_add_eq.mpr
          ((eq_div_iff dn).mpr (mul_left_cancel₀ (sub_ne_zero.mpr ne)
            (by linear_combination hw - hz)))
    · obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp e
      have r : u = v + k * (2 * π) := by simpa [mul_assoc] using congrArg im hk
      rcases lt_trichotomy k 0 with l | rfl | l
      · linarith only [r, hu.1.1, hv.1.2, w4_mr w4_p2.le
          (by exact_mod_cast Int.le_sub_one_of_lt l : (k : ℝ) ≤ -1)]
      · simpa using r
      · linarith only [r, hu.1.2, hv.1.1, w4_mr w4_p2.le
          (by exact_mod_cast Int.add_one_le_of_lt l : (1 : ℝ) ≤ k)]
    · rcases eq_or_lt_of_le ht.2 with rfl | lt; · exact .inl rfl
      have nb : |n| ≤ ⌈‖d‖⌉ := Int.cast_le (R := ℝ).mp (by
        rw [Int.cast_abs]; exact ((r1 ▸ abs_re_le_norm _).trans_eq
          (by rw [norm_mul, w4_en, mul_one])).trans (Int.le_ceil _))
      refine .inr (mem_biUnion (Finset.mem_Icc.mpr (abs_le.mp nb)) ⟨⟨ht.1, lt⟩, ?_⟩)
      set z := w4_ei t
      linear_combination z * (by
        rw [mul_comm (star d), ← star_mul, star_def, add_conj, r1]; push_cast; rfl :
        d * z + star d * star z = 2 * n) - star d * (by
          rw [star_def, mul_conj, normSq_eq_norm_sq, w4_en, one_pow, ofReal_one] : z * star z = 1)
  set c := (√3 * s)⁻¹; have sn := (inv_pos.mpr hs).ne'
  have q {t a b} {n : ℤ} (e : a * (w4_pe x t).re + b * (w4_pe x t).im = n) :
      ∃ n : ℤ, (x * (⟨a, -b⟩ : ℂ) * w4_ei t).re = n :=
    ⟨n, by simp [← e, w4_pe]; ring1⟩
  exact (((tf s⁻¹ c (sn <| congrArg re ·)).union (tf 0 (2 * c) fun h => by
    simpa [c, hs.ne', w4_s3.1.ne'] using congrArg im h)).union
    (tf s⁻¹ (-c) (sn <| congrArg re ·))).subset fun t ⟨ht, g⟩ => not_not.mp fun k => g fun n =>
      ⟨fun e => k (.inl (.inl ⟨ht, q (by rw [← e, w4_lc]; ring1)⟩)),
       fun e => k (.inl (.inr ⟨ht, q (by rw [← e, w4_lc]; ring1)⟩)),
       fun e => k (.inr ⟨ht, q (by rw [← e, w4_lc]; ring1)⟩)⟩
private noncomputable def w4_tE (s : ℝ) (p : ℤ × ℤ → EuclideanSpace ℝ (Fin 3)) (u : ℤ × ℤ) (k :
    Bool) : ℝ := let f a b := (‖p a - p b‖ / s - 1) ^ 2
  if k then f (u.1 + 1, u.2 + 1) u + f (u.1, u.2 + 1) u + f (u.1 + 1, u.2 + 1) (u.1, u.2 + 1)
  else f (u.1 + 1, u.2) u + f (u.1 + 1, u.2 + 1) u + f (u.1 + 1, u.2 + 1) (u.1 + 1, u.2)
private noncomputable def w4_in (R : ℕ) : Finset (ℤ × ℤ) := (hexBall R).filter
  fun u => ∀ q ∈ w4_cr u.1 u.2, q ∈ hexBall R
private lemma w4_sd {a b : ℂ} {t : ℝ} (ht : 0 ≤ t) (h : ‖a‖ + ‖b‖ ≤ t) : |w4_sc a - w4_sc b| ≤ t / 4
    * ‖a - b‖ := by
  rw [show w4_sc a - w4_sc b = (‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) / 4 by unfold w4_sc; ring1, abs_div,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)), abs_of_pos (zero_lt_four :
      (0 : ℝ) < 4)]
  linarith only [mul_le_mul h (abs_norm_sub_norm_le a b) (abs_nonneg _) ht]
private lemma w4_Fm (k : Bool) (s : ℝ) (z : ℤ × ℤ → ℂ) : Measurable (w4_pF k s z) := by
  have c := (w4_lk s).measurable; have ic := measurable_of_countable (Int.cast : ℤ → ℝ)
  have m1 := w4_mf.comp c.fst; have m2 := w4_mf.comp c.snd
  have f (g : ℤ × ℤ → ℂ) := (measurable_of_countable g).comp (m1.prodMk m2)
  exact .ite (measurableSet_le (c.snd.sub (ic.comp m2)) (c.fst.sub (ic.comp m1)))
    (f fun p => w4_wD k s (z (p.1 + 1, p.2) - z p) (z (p.1 + 1, p.2 + 1) - z (p.1 + 1, p.2)))
    (f fun p => w4_wD k s (z (p.1 + 1, p.2 + 1) - z (p.1, p.2 + 1)) (z (p.1, p.2 + 1) - z p))
private def w4_mc (r : ℝ) (Z F G : ℂ → ℂ) : Prop := ∀ m : ℤ,
  (∀ t ∈ Icc 0 r, w4_cf Z m t = ∫ u in Ioo 0 t, (w4_cf F (m - 1) u + w4_cf G (m + 1) u)) ∧
  ∀ x ∈ Ioo 0 r, (m : ℂ) * w4_cf Z m x = x * (w4_cf F (m - 1) x - w4_cf G (m + 1) x)
private lemma w4_md {r R s L : ℝ} (rq : r < R) (hs : 0 < s) (z : ℤ × ℤ → ℂ) (z0' : z (0, 0) = 0)
    (fb : ∀ {w}, w ∈ ball 0 R → ∀ k, ‖w4_pF k s z w‖ ≤ L) :
    w4_mc r (w4_pZ s z) (w4_pF false s z) (w4_pF true s z) := fun m => by
  set Z := w4_pZ s z; set F := w4_pF false s z; set G := w4_pF true s z; have Zc := w4_Zc s z
  let em (k : ℤ) (t : ℝ) := w4_ei (-k * t)
  have mc k : Continuous (em k) := w4_ec.comp (continuous_const.mul continuous_id)
  have me t : em m t * w4_ei t = em (m - 1) t ∧ em m t * star (w4_ei t) = em (m + 1) t :=
    ⟨by simp only [em, ← w4_ea]; congr 1; push_cast; ring1, by
      simp only [em, w4_ei, star_def, ← exp_conj, map_mul, conj_ofReal, conj_I, ← Complex.exp_add]
      congr 1; push_cast; ring1⟩
  have fi {x} (a : 0 ≤ x) (b : x ≤ r) k n := w4_ii (w4_Fm k s z) (fun t
    => fb (w4_pb a (b.trans_lt rq) t) k) n
  have dr {f : ℝ → ℂ} {c : ℂ} {t} (ng : w4_ng s (f t)) (hf : HasDerivAt f c t) : HasDerivAt (fun v
      => Z (f v)) (F (f t) * c + G (f t) * star c) t := by
    set v := f t; set a := ⌊(w4_lc s v).1⌋; set b := ⌊(w4_lc s v).2⌋
    have bx := (w4_lk s).continuousAt.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨lt_of_le_of_ne (Int.floor_le _) (ng a).1.symm, Int.lt_floor_add_one _⟩, ⟨lt_of_le_of_ne
      (Int.floor_le _) (ng b).2.1.symm, Int.lt_floor_add_one _⟩⟩)
    have mk d e (fg : ∀ k, w4_pF k s z v = w4_wD k s d e) (ev : ∀ᶠ w in nhds v, w4_bZ z a b (w4_lc
      s w) = z (a, b) + ((w4_lc s w).1 - a : ℝ) * d + ((w4_lc s w).2 - b : ℝ) * e) : HasDerivAt
      (fun u => Z (f u)) (F v * c + G v * star c) t := by
      rw [show F v = _ from fg false, show G v = _ from fg true]
      have eZ : Z =ᶠ[nhds v] fun w =>
          w4_wD false s d e * w + w4_wD true s d e * star w + (z (a, b) - a * d - b * e) :=
        (bx.and ev).mono fun w ⟨h, q⟩ => by
          dsimp only [Z, w4_pZ]; rw [Int.floor_eq_iff.mpr ⟨h.1.1.le, h.1.2⟩,
            Int.floor_eq_iff.mpr ⟨h.2.1.le, h.2.2⟩, q, ← (w4_wd hs d e w).1]; push_cast; ring1
      exact (((hf.const_mul _).add ((conjCLE.hasFDerivAt.comp_hasDerivAt t hf).const_mul
        _)).add_const _).congr_of_eventuallyEq (eZ.comp_tendsto hf.continuousAt)
    have c1 := (w4_lk s).fst.sub (continuous_const (y := (a : ℝ)))
    have c2 := (w4_lk s).snd.sub (continuous_const (y := (b : ℝ)))
    rcases lt_or_gt_of_ne (fun e : (w4_lc s v).2 - b = (w4_lc s v).1 - a =>
      (ng (a - b)).2.2 (by push_cast; linarith only [e])) with h | h
    · exact mk _ _ (fun _ => if_pos h.le) (mem_of_superset ((isOpen_lt c2 c1).mem_nhds h)
        fun w (l : (w4_lc s w).2 - b < (w4_lc s w).1 - a) => by
          change w4_bZ z a b _ = _; dsimp only [w4_bZ]; rw [max_eq_left l.le, min_eq_right l.le,
            max_eq_right (sub_nonneg.mpr l.le), max_eq_left (sub_nonpos.mpr l.le)]
          push_cast; ring1)
    · exact mk _ _ (fun _ => if_neg h.not_ge) (mem_of_superset ((isOpen_lt c1 c2).mem_nhds h)
        fun w (l : (w4_lc s w).1 - a < (w4_lc s w).2 - b) => by
          change w4_bZ z a b _ = _; dsimp only [w4_bZ]; rw [max_eq_right l.le, min_eq_left l.le,
            max_eq_left (sub_nonpos.mpr l.le), max_eq_right (sub_nonneg.mpr l.le)]
          push_cast; ring1)
  refine ⟨fun u ⟨hu, ur⟩ => ?_, fun x hx => ?_⟩
  · let H (p : ℝ × ℝ) := em (m - 1) p.2 * F (w4_pe p.1 p.2) + em (m + 1) p.2 * G (w4_pe p.1 p.2)
    have fp k n := ((mc n).comp continuous_snd).measurable.mul ((w4_Fm k s z).comp w4_pc.measurable)
    have Hm : Measurable H := (fp false _).add (fp true _)
    have Hb p (h : p ∈ Ioo 0 u ×ˢ Ioc 0 (2 * π)) : ‖H p‖ ≤ L + L := by
      have o := fb (w4_pb h.1.1.le (h.1.2.trans (ur.trans_lt rq)) p.2)
      exact norm_add_le_of_le (by simpa only [em, norm_mul, w4_en, one_mul] using o false)
        (by simpa only [em, norm_mul, w4_en, one_mul] using o true)
    have sw := (w4_sw measurableSet_Ioc measure_Ioc_lt_top.ne Hm Hb).2
    have rf {c : ℝ} (h : c ≠ 0) : {v ∈ Icc 0 u | ∃ n : ℤ, v * c = n}.Finite := ((Finset.Icc (-⌈u *
      |c|⌉) ⌈u * |c|⌉).finite_toSet.image fun n : ℤ => (n : ℝ) / c).subset
        fun v ⟨hv, n, e⟩ => ⟨n, Finset.mem_Icc.mpr (abs_le.mp (Int.cast_le (R := ℝ).mp (by
          rw [Int.cast_abs, ← e, abs_mul, abs_of_nonneg hv.1]
          exact (w4_mr (abs_nonneg c) hv.2).trans (Int.le_ceil _)))),
          by dsimp only; rw [← e, mul_div_cancel_right₀ _ h]⟩
    rw [setIntegral_congr_ae (g := fun t => em m t * Z (w4_pe u t)) measurableSet_Ioc
      (mem_of_superset (compl_mem_ae_iff.mpr ((w4_cn hs zero_lt_one).measure_zero volume))
        fun t nS ht => by
        have n0 := not_not.mp (fun g => nS ⟨Ioc_subset_Icc_self ht, g⟩) 0
        rw [w4_pe, ofReal_one, one_mul, Int.cast_zero] at n0
        have ls v : w4_lc s (w4_pe v t) = (v * (w4_lc s (w4_ei t)).1, v * (w4_lc s (w4_ei t)).2)
          := Prod.ext
          (by simp only [w4_lc, w4_pe, mul_re, mul_im, ofReal_re, ofReal_im]; ring1)
            (by simp only [w4_lc, w4_pe, mul_im, ofReal_re, ofReal_im]; ring1)
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le hu]
        exact (w4_ft (f := fun v => em m t * Z (w4_pe v t)) (g := fun v => H (v, t))
          (s := {v ∈ Icc 0 u | ¬ w4_ng s (w4_pe v t)}) ((((rf
          n0.1).union (rf n0.2.1)).union (rf n0.2.2)).subset fun v ⟨k, g⟩ => not_not.mp fun h =>
            g fun n => ⟨fun e => h (.inl (.inl ⟨k, n, by rwa [ls] at e⟩)),
              fun e => h (.inl (.inr ⟨k, n, by rwa [ls] at e⟩)),
              fun e => h (.inr ⟨k, n, by rwa [ls, ← mul_sub] at e⟩)⟩) hu
          (continuous_const.mul (Zc.comp (continuous_ofReal.mul continuous_const))).continuousOn
          (fun v ⟨hv, ng⟩ => ((dr (f := (w4_pe · t)) (not_not.mp fun g => ng ⟨Ioo_subset_Icc_self
            hv, g⟩) ((ofRealCLM.hasDerivAt (x := v)).mul_const _)).const_mul (em m t)).congr_deriv
            (by
              simp only [H, ofRealCLM_apply, ofReal_one, one_mul]
              linear_combination F (w4_pe v t) * (me t).1 + G (w4_pe v t) * (me t).2))
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hu).mpr
            (w4_jO (Hm.comp (measurable_id'.prodMk measurable_const)) fun v k => Hb _ ⟨k, ht⟩))
          ).trans (by simp [Z, w4_pe, w4_pZ, w4_bZ, w4_lc, z0'])),
      ← integral_of_le w4_p2.le] at sw
    exact (congrArg (((2 * π : ℝ) : ℂ)⁻¹ * ·) sw.symm).trans ((integral_const_mul _ _).symm.trans
      (setIntegral_congr_fun measurableSet_Ioo fun v k => by
        rw [← integral_of_le w4_p2.le, intervalIntegral.integral_add (fi k.1.le
          (k.2.le.trans ur) false _) (fi k.1.le (k.2.le.trans ur) true _), mul_add]
        rfl))
  · let g t := em m t * Z (w4_pe x t)
    have gc : Continuous g := (mc m).mul (Zc.comp (continuous_const.mul w4_ec))
    have i1 := (gc.const_mul (-(m : ℂ) * I)).intervalIntegrable (μ := volume) 0 (2 * π)
    have f0 := fi hx.1.le hx.2.le false (m - 1); have f1 := fi hx.1.le hx.2.le true (m + 1)
    have i2 := (f0.sub f1).const_mul ((x : ℂ) * I)
    have ft := w4_ft (f := g) (g := fun t => -(m : ℂ) * I * g t + x * I * (em (m - 1) t * F (w4_pe
      x t) - em (m + 1) t * G (w4_pe x t))) (w4_cn hs hx.1) w4_p2.le gc.continuousOn
      (fun t ⟨ht, ng⟩ => (((w4_de (-(m : ℝ)) t).congr_deriv (by push_cast; rfl)).mul
        (dr (f := w4_pe x) (not_not.mp fun k => ng ⟨Ioo_subset_Icc_self ht, k⟩)
          ((by simpa using w4_de 1 t : HasDerivAt w4_ei (I * w4_ei t) t).const_mul (x : ℂ)))
        ).congr_deriv (by
          have ⟨e1, e2⟩ := me t
          simp only [g, star_def, map_mul, conj_ofReal, conj_I] at e2 ⊢
          linear_combination (x : ℂ) * I * F (w4_pe x t) * e1 - x * I * G (w4_pe x t) * e2))
      (i1.add i2)
    rw [show g (2 * π) = g 0 by
      simpa [g, em, w4_pe, w4_ei] using
        congrArg₂ (fun a b => a * Z (x * b)) (w4_ep (-m)) (w4_ep 1),
      sub_self, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub f0 f1] at ft
    have e := congrArg (((2 * π : ℝ) : ℂ)⁻¹ * ·) ft; simp only [w4_cf, em, g, mul_zero] at e ⊢
    exact mul_right_cancel₀ I_ne_zero (by linear_combination -e)
private lemma w4_ts (R : ℕ) (s : ℝ) (q : ℤ × ℤ → EuclideanSpace ℝ (Fin 3)) :
    (∑ u ∈ w4_in R, (w4_tE s q u false + w4_tE s q u true)) ≤ 4 * hexStrainEnergy R s q := by
  let f u v := (‖q u - q v‖ / s - 1) ^ 2; let H := hexBall R
  let g (u d : ℤ × ℤ) : ℝ := if u + d ∈ H then f u (u + d) else 0
  have cm {d} (k : d ∈ w4_cr 0 0) {u} (hu : u ∈ w4_in R) : u + d ∈ H := (Finset.mem_filter.mp
    hu).2 _
    (by simp only [w4_cr, Finset.mem_insert, Finset.mem_singleton, zero_add] at k ⊢
        rcases k with rfl | rfl | rfl | rfl <;> simp [Prod.add_def])
  have sh a d (h1 : a ∈ w4_cr 0 0 := by simp [w4_cr]) (h2 : a + d ∈ w4_cr 0 0 := by simp [w4_cr]) :
    (∑ u ∈ w4_in R, f (u + (a
    + d)) (u + a)) ≤ ∑ v ∈ H, g v d := (Finset.sum_congr rfl
    fun u hu => by
      have m := add_assoc u a d ▸ cm h2 hu
      simp only [g, f, ← add_assoc, m, ↓reduceIte, norm_sub_rev]).trans_le
      ((Finset.sum_image (f := (g · d)) fun _ _ _ _ => add_right_cancel).symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (fun _ v => let ⟨u, hu, e⟩ := Finset.mem_image.mp v
          e ▸ cm h1 hu) fun _ _ _ => by dsimp only [g]; split_ifs; exacts [sq_nonneg _, le_rfl]))
  have tt : (∑ v ∈ H, g v (1, 0)) + (∑ v ∈ H, g v (0, 1)) + (∑ v ∈ H, g v (1, 1)) ≤ 2 *
      hexStrainEnergy R s q := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hexStrainEnergy, ← mul_assoc,
      mul_one_div_cancel two_ne_zero, one_mul]
    refine Finset.sum_le_sum fun v _ => (show g v (1, 0) + g v (0, 1) + g v (1, 1) = ∑ w ∈ ({v +
      (1, 0), v + (0, 1), v + (1, 1)} : Finset _).filter (· ∈ H), if v.1 < w.1 ∨ v.1 = w.1 ∧ v.2 <
      w.2 then if hexNorm (w.1 - v.1, w.2 - v.2) = 1 then
          f v w else 0 else 0 by
      rw [Finset.sum_filter, Finset.sum_insert (by simp [Prod.ext_iff]),
        Finset.sum_insert (by simp [Prod.ext_iff]), Finset.sum_singleton]
      simp [g, H, hexNorm, add_assoc]).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (fun _ h => (Finset.mem_filter.mp h).2)
        fun _ _ _ => by split_ifs; exacts [sq_nonneg _, le_rfl, le_rfl])
  have s0 d (h : d ∈ w4_cr 0 0 := by simp [w4_cr]) : (∑ u ∈ w4_in R, f (u + d) u) ≤ ∑ v ∈ H, g v d
      := by
    simpa only [f, zero_add, add_zero] using sh 0 d (Finset.mem_insert_self ..) (by rwa [zero_add])
  have se : (∑ u ∈ w4_in R, (w4_tE s q u false + w4_tE s q u true)) = ∑ u ∈ w4_in R, (f (u + (1,
    0)) u + f (u + (0, 1)) u + 2 * f (u + (1, 1)) u + f (u + (1, 1)) (u + (0, 1)) + f (u + (1, 1))
    (u + (1, 0))) := Finset.sum_congr rfl fun ⟨_, _⟩ _ => by
      simp only [w4_tE, f, ↓reduceIte, Bool.false_eq_true, Prod.mk_add_mk, add_zero]; ring1
  have s1 := sh (0, 1) (1, 0); have s2 := sh (1, 0) (0, 1)
  rw [Prod.mk_add_mk, zero_add, add_zero] at s1 s2
  simp only [two_mul, Finset.sum_add_distrib] at se ⊢
  linarith only [se, s0 (1, 0), s0 (0, 1), s0 (1, 1), s1, s2, tt]
private lemma w4_gs {r L : ℝ} (hr : 0 < r) (rr : r ≤ 1 / 800) (Lr : L * r ≤ 1 / 200)
    {Z F G : ℂ → ℂ} (Zc : Continuous Z) (Fm : Measurable F) (Gm : Measurable G)
    (Zb : ∀ w ∈ ball 0 r, ‖Z w‖ ≤ 1 / 50) (Fb : ∀ w ∈ ball 0 r, ‖F w‖ ≤ L)
    (Gb : ∀ w ∈ ball 0 r, ‖G w‖ ≤ L) (md : w4_mc r Z F G)
    (iE : IntegrableOn (fun w => (‖F w‖ - w4_sc (Z w)) ^ 2) (ball 0 r))
    (qE : (∫ w in ball 0 r, (‖F w‖ - w4_sc (Z w)) ^ 2) + (∫ w in ball 0 r, ‖G w‖ ^ 2) ≤
      r ^ 6 / 10 ^ 7) : False := by
  set ep := r ^ 6 / 10 ^ 7
  have r2 := sq_pos_of_pos hr; have pr := mul_pos pi_pos r2
  have r9 : r ^ 2 ≤ 1 / 640000 := (w4_sq hr.le rr).trans (by norm_num1)
  have cZ := w4_cb Zc.measurable Zb; have cF := w4_cb Fm Fb; have cG := w4_cb Gm Gb
  have iF := w4_qi Fm Fb; have iZ := w4_qi Zc.measurable Zb
  have IE := (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans qE
  have IG := (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans qE
  have pF := w4_ps hr Fm Fb; have pG := w4_ps hr Gm Gb
  have gB m : w4_ur r G m ≤ ep := (pG.summable.le_tsum m fun _ _ => w4_un ..).trans
    (pG.tsum_eq.trans_le IG)
  have cc m : Continuous (w4_cf Z m) := continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ((w4_ec.comp
    (continuous_const.mul continuous_snd)).mul (Zc.comp w4_pc)) 0 (2 * π))
  have mb {t} (ht : 0 < t) (tr : t ≤ r) m := w4_mg ht m (cc m) ⟨(cF _).1, fun x k => (cF _).2 x
    ⟨k.1, k.2.trans_le tr⟩⟩ ⟨(cG _).1, fun x k => (cG _).2 x ⟨k.1, k.2.trans_le tr⟩⟩ (fun u k => (md
    m).1 u ⟨k.1, k.2.trans tr⟩) fun x k => (md m).2 x ⟨k.1, k.2.trans_le tr⟩
  let a (k : ℕ) := ((k + 1 : ℤ) : ℂ) * w4_cf Z (k + 1) r / r ^ (k + 1)
  let d k := ‖a k‖ ^ 2 * r ^ (2 * k) / (k + 1); have dn k : 0 ≤ d k := by positivity
  have mn {m} (hm : m < 0) : w4_ur r F m ≤ w4_ur r G (m + 2) := by
    simpa only [w4_ur, add_sub_cancel_right, add_assoc, one_add_one_eq_two] using w4_ml w4_p2.le
      ((mb hr le_rfl (m + 1)).2.1 (Int.add_one_le_iff.mpr hm))
  have mp (k : ℕ) : 2 * π * (∫ x in Ioo 0 r, x * ‖w4_cf F k x - a k * x ^ k‖ ^ 2) = w4_ur r G ((k :
      ℤ) + 2) ∧ π * r ^ 2 * d k + w4_ur r G ((k : ℤ) + 2) = w4_ur r F k := by
    have h := (mb hr le_rfl ((k : ℤ) + 1)).2.2 k rfl
    simp only [add_sub_cancel_right, add_assoc, one_add_one_eq_two] at h
    exact ⟨congrArg (2 * π * ·) h.1, by
      have e := congrArg (2 * π * ·) h.2
      rwa [mul_add, show 2 * π * (‖a k‖ ^ 2 * (r ^ (2 * k + 2) / (2 * ((k : ℝ) + 1)))) = π * r ^ 2 *
        d k by dsimp only [d]; rw [pow_add, ← div_div]; ring1] at e⟩
  have s9 {w} (h : w ∈ ball 0 r) : w4_sc (Z w) ^ 2 ≤ 121 / 100 := (w4_sq (w4_s0 _).le (by
    unfold w4_sc; linarith only [w4_sq (norm_nonneg _) (Zb w h)] :
    w4_sc (Z w) ≤ 11 / 10)).trans (by norm_num1)
  have db (I : Finset ℕ) : ∑ k ∈ I, d k ≤ 2 := le_of_mul_le_mul_left (by
    have h := w4_il measurableSet_ball iF (w4_ic measure_ball_lt_top.ne 1) iE (19 / 10) 3 fun w m =>
      by
        linarith only [s9 m, sq_nonneg (w4_sc (Z w) - 2 * (‖F w‖ - w4_sc (Z w)))]
    rw [setIntegral_const, smul_eq_mul, mul_one, w4_vb 0 hr.le] at h
    have r6 : ep ≤ r ^ 2 / 10 := by
      have := w4_ml r2.le (pow_le_one₀ hr.le (rr.trans (by norm_num1)) (n := 4))
      dsimp only [ep]; linarith only [this, r2]
    rw [Finset.mul_sum]; exact ((Finset.sum_le_sum fun k _ => (le_add_of_nonneg_right (w4_un r G
      _)).trans_eq (mp k).2).trans ((Finset.sum_image (f := w4_ur r F) (g := Nat.cast)
        fun _ _ _ _ => Int.ofNat.inj).symm.trans_le ((pF.summable.sum_le_tsum _ fun m _ => w4_un r F
          m).trans_eq pF.tsum_eq))).trans
      (by linarith only [h, IE.trans r6, w4_mr r2.le w4_p3.le])) pr
  have ds := summable_of_sum_le dn db; have dS := ds.tsum_le_of_sum_le db
  have d0 : d 0 = ‖a 0‖ ^ 2 := by simp [d]
  have d2 : d 0 ≤ 2 := (ds.le_tsum 0 fun k _ => dn k).trans dS
  let P (q : ℝ) := π * (q * r) ^ 2; let Q q := P q * r ^ 2; set T := (∑' k, d k) - d 0
  have Pp q : 0 ≤ P q := mul_nonneg pi_pos.le (sq_nonneg _)
  have Qp q : 0 ≤ Q q := mul_nonneg (Pp q) r2.le
  have dq {q} (u : 0 ≤ q) (v : q ≤ 1) : d 0 * q ^ 2 ≤ 2 := (mul_le_of_le_one_right (dn 0)
    (pow_le_one₀ u v)).trans d2
  set e0 := r ^ 2 / 2000; have he : 0 < e0 := by positivity
  have qp {q : ℝ} (h : 1 / 4 ≤ q) : 0 < q := lt_of_lt_of_le (by norm_num1) h
  have bm {q} (h : q ≤ 1) := ball_subset_ball (x := (0 : ℂ)) (mul_le_of_le_one_left hr.le h)
  have gq {q} (q1 : 1 / 4 ≤ q) : r ^ 4 ≤ 16 / 3 * Q q := by
    have := w4_mr (mul_nonneg pi_pos.le (pow_nonneg hr.le 4)) (w4_sq (by norm_num1) q1)
    dsimp only [P, Q]; linarith only [this, w4_mr (pow_nonneg hr.le 4) w4_p3.le,
      (by ring1 : q ^ 2 * (π * r ^ 4) = π * (q * r) ^ 2 * r ^ 2)]
  have eB {q} (q1 : 1 / 4 ≤ q) : ep ≤ 1 / 10 ^ 8 * Q q :=
    ((by dsimp only [ep]; ring1 : ep = r ^ 2 / 10 ^ 7 * r ^ 4) ▸ mul_le_mul
      (by linarith only [r9] : r ^ 2 / 10 ^ 7 ≤ 1 / 10 ^ 12) (gq q1) (pow_nonneg hr.le 4)
      (by norm_num1)).trans (by linarith only [Qp q])
  have ge {q x} (q1 : 1 / 4 ≤ q) (hx : x ≤ ep) : (e0⁻¹ + 1) * x ≤ 11 / 10000 * Q q := (w4_ml
    (add_nonneg (inv_nonneg.mpr he.le) zero_le_one) hx).trans (by
      rw [show (e0⁻¹ + 1) * ep = 2000 / 10 ^ 7 * r ^ 4 + ep by
        dsimp only [e0, ep]; rw [inv_div, add_mul, one_mul, div_mul_div_comm,
          show 2000 * r ^ 6 = r ^ 2 * (2000 * r ^ 4) by ring1, mul_div_mul_left _ _ r2.ne',
          mul_div_right_comm]]
      linarith only [gq q1, eB q1, Qp q])
  have c1 {q} (q1 : 1 / 4 ≤ q) (q2 : q ≤ 1) : |(∫ w in ball 0 (q * r), ‖F w‖ ^ 2) - P q * ∑' k, d
    k * (q ^ 2) ^ k| ≤ 21 / 10000 * Q q := by
    have tr := mul_le_of_le_one_left hr.le q2; have q0 : q ^ 2 ≤ 1 := pow_le_one₀ (qp q1).le q2
    have sq := w4_dq dn ds (sq_nonneg q) q0
    have pw : HasSum (fun m : ℤ => if 0 ≤ m then P q * (d m.toNat * (q ^ 2) ^ m.toNat) else 0) (P
        q * ∑' k, d k * (q ^ 2) ^ k) :=
      ((w4_hs sq 0).mul_left (P q)).congr_fun fun _ => by rw [Nat.cast_zero, mul_ite, mul_zero]
    have df := (w4_ps (mul_pos (qp q1) hr) Fm fun w h => Fb w (bm q2 h)).sub pw
    rw [← df.tsum_eq, ← Real.norm_eq_abs]; refine ((norm_tsum_le_tsum_norm df.summable.norm).trans
      (w4_hl df.summable.norm.hasSum ((pw.mul_left e0).add (((Equiv.addRight 2).hasSum_iff.mpr
        pG).mul_left (e0⁻¹ + 1))) fun m => ?_)).trans ?_
    · dsimp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, Equiv.coe_addRight,
        Real.norm_eq_abs]
      by_cases hm : 0 ≤ m
      · have h := w4_da hr he (mul_pos (qp q1) hr) tr (a m.toNat) m.toNat (cF m.toNat).1 (cF
        m.toNat).2
        rw [show ‖a m.toNat‖ ^ 2 * (q * r) ^ (2 * m.toNat) / (m.toNat + 1) = d m.toNat * (q ^ 2) ^
          m.toNat by dsimp only [d]; rw [mul_pow, pow_mul]; ring1, (mp m.toNat).1] at h
        simpa only [w4_ur, P, hm, ↓reduceIte, Int.toNat_of_nonneg hm] using h
      · simp only [hm, ↓reduceIte, sub_zero, mul_zero, zero_add, abs_of_nonneg (w4_un _ F m)]
        rw [w4_ur]
        exact ((w4_ms hr tr (cF m).1 (cF m).2).trans (mn (lt_of_not_ge hm))).trans
          (le_mul_of_one_le_left (w4_un r G _) (le_add_of_nonneg_left (inv_nonneg.mpr he.le)))
    · have ts := (sq.tsum_le_tsum (fun k => mul_le_of_le_one_right (dn k) (pow_le_one₀ (sq_nonneg
      q) q0)) ds).trans dS
      linarith only [ge q1 IG, (w4_ml he.le (w4_ml (Pp q) ts)).trans_eq
        (by dsimp only [e0]; ring1 : e0 * (P q * 2) = 1 / 1000 * Q q)]
  have rk {B H} m k (c : Measurable (w4_cf H m) ∧ ∀ x ∈ Ioo 0 r, ‖w4_cf H m x‖ ≤ B) := w4_ri (q :=
    fun x => w4_cf H m x - a 0 * x ^ k) hr (c.1.sub (w4_pm (a 0) k)) fun x h => norm_sub_le_of_le
    (c.2 x h) (w4_pk _ k x h)
  have z1 : 2 * π * (∫ x in Ioo 0 r, x * ‖w4_cf Z 1 x - a 0 * x ^ 1‖ ^ 2) ≤ 4 * ep := (w4_ml
    w4_p2.le (w4_il measurableSet_Ioo (rk 1 1 (cZ 1)) (rk 0 0 (cF 0)) (w4_ri hr (cG 2).1 (cG 2).2)
      2 2 fun x m => by
        have q := (md 1).2 x m
        simp only [Int.cast_one, one_mul, sub_self, one_add_one_eq_two] at q
        rw [show w4_cf Z 1 x - a 0 * x ^ 1 = x * (w4_cf F 0 x - a 0 * x ^ 0 - w4_cf G 2 x) by
          rw [pow_one, pow_zero]; linear_combination q, norm_mul, Complex.norm_of_nonneg m.1.le,
            mul_pow]
        linarith only [w4_ml m.1.le ((mul_le_of_le_one_left (sq_nonneg _) ((w4_sq m.1.le
          m.2.le).trans (r9.trans (by norm_num1 : _ ≤ (1 : ℝ))))).trans
            (w4_s2 (w4_cf F 0 x - a 0 * x ^ 0) (w4_cf G 2 x)))])).trans
      (by
        have m0 := (mp 0).1; have g2 := gB 2
        simp only [Nat.cast_zero, zero_add, w4_ur] at m0 g2; linarith only [m0, g2])
  have u1 {q} (q1 : 1 / 4 ≤ q) (q2 : q ≤ 1) : |w4_ur (q * r) Z 1 - P q * (d 0 * q ^ 2 * r ^ 2 /
      2)| ≤ 1 / 500 * Q q := by
    have h := w4_da hr (by norm_num1 : (0 : ℝ) < 1 / 600) (mul_pos (qp q1) hr)
      (mul_le_of_le_one_left hr.le q2) (a 0) 1 (cZ 1).1 (cZ 1).2
    simp only [mul_one, Nat.cast_one, one_add_one_eq_two, ← d0, show ((1 / 600 : ℝ)⁻¹ + 1) = 601
      by norm_num1, show π * (q * r) ^ 2 * (d 0 * (q * r) ^ 2 / 2) = P q * (d 0 * q ^ 2 * r ^ 2 /
        2) by dsimp only [P]; ring1] at h
    rw [w4_ur]; linarith only [h, z1, eB q1, w4_mr (Qp q) (dq (qp q1).le q2), Qp q,
      (by dsimp only [Q]; ring1 : P q * (d 0 * q ^ 2 * r ^ 2 / 2) = 1 / 2 * (d 0 * q ^ 2 * Q q))]
  have iS : IntegrableOn (fun w => w4_sc (Z w) ^ 2) (ball 0 r) := w4_iO measurableSet_ball
    measure_ball_lt_top.ne ((((Zc.norm.pow 2).div_const 4).const_add 1).pow 2).measurable fun w h
    => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (s9 h)
  have i1 q := w4_ic (s := ball (0 : ℂ) (q * r)) measure_ball_lt_top.ne 1
  have j1 {q} (h : 0 ≤ q) : (∫ _ in ball (0 : ℂ) (q * r), (1 : ℝ)) = P q := by
    simp [w4_vb 0 (mul_nonneg h hr.le), P]
  have c2 {q} (q1 : 1 / 4 ≤ q) (q2 : q ≤ 1) : |(∫ w in ball 0 (q * r), w4_sc (Z w) ^ 2) - P q * ∑'
    k, d k * (q ^ 2) ^ k| ≤ 21 / 5000 * Q q := by
    have bq := bm q2
    have fs := ((abs_sub_comm _ _).trans (congrArg abs
      (integral_sub (iF.mono_set bq) (iS.mono_set bq)).symm)).trans_le
      (abs_integral_le_integral_abs.trans (w4_il measurableSet_ball ((iF.mono_set bq).sub
      (iS.mono_set bq)).norm (i1 q) (iE.mono_set bq) (2 * e0) (e0⁻¹ + 1) fun w h =>
      (Real.norm_eq_abs _).trans_le ((w4_ad he).trans (add_le_add
          (by linarith only [w4_ml he.le (s9 (bq h)), he]) le_rfl))))
    rw [j1 (qp q1).le, show 2 * e0 * P q = 1 / 1000 * Q q by
      dsimp only [e0, Q]; ring1] at fs
    exact (abs_sub_le _ _ _).trans ((add_le_add (fs.trans (add_le_add le_rfl (ge q1
      ((setIntegral_mono_set iE (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ bq)).trans IE))))
      (c1 q1 q2)).trans_eq (by ring1))
  have fS : (∫ w in ball 0 r, ‖F w‖ ^ 2) - w4_ur r F 0 ≤ π * r ^ 2 * (T + 21 / 10000 * r ^ 2)
      := by
    have k0 := (le_abs_self _).trans (c1 (by norm_num1) le_rfl); have m0 := (mp 0).2
    simp only [P, Q, one_pow, one_mul, mul_one] at k0; rw [Nat.cast_zero, zero_add] at m0
    dsimp only [T]; linarith only [k0, m0, w4_un r G 2]
  have h2 : 1 + d 0 * (1 / 4) * r ^ 2 / 4 - 3 / 500 * r ^ 2 ≤ ∑' k, d k * (1 / 4) ^ k := by
    have hq : (1 / 4 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num
    have ht : 0 < 1 / 2 * r := by linarith only [hr]
    have bq := bm hq.2
    have pZ := w4_ps ht Zc.measurable fun w m => Zb w (bq m)
    have f1 := (w4_il measurableSet_ball (iS.mono_set bq).neg (i1 (1 / 2)) (iZ.mono_set bq) (-1)
      (-(1 / 2)) fun w _ => by
        dsimp [Pi.neg_apply]; unfold w4_sc; linarith only [sq_nonneg (‖Z w‖ ^ 2)]).trans_eq'
          (integral_neg _)
    have u' := (abs_le.mp (u1 hq.1 hq.2)).1; have k2 := (le_abs_self _).trans (c2 hq.1 hq.2)
    rw [j1 (q := 1 / 2) (by norm_num1)] at f1
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num1] at u' k2
    exact le_of_mul_le_mul_left (a := P (1 / 2)) (by linarith only [f1, k2, u', Qp (1 / 2),
      (pZ.summable.le_tsum 1 fun k _ => w4_un _ Z k).trans_eq pZ.tsum_eq, (by dsimp [Q]; ring1 :
        P (1 / 2) * (1 + d 0 * (1 / 4) * r ^ 2 / 4 - 3 / 500 * r ^ 2) = P (1 / 2) + 1 / 2 * (P (1
          / 2) * (d 0 * (1 / 4) * r ^ 2 / 2)) - 3 / 500 * Q (1 / 2))]) (mul_pos pi_pos
      (sq_pos_of_pos ht))
  have ub {q} (q1 : 1 / 4 ≤ q) (q2 : q ≤ 1) : (∑' k, d k * (q ^ 2) ^ k) ≤ 1 + d 0 * q ^ 2 * r ^ 2
      / 4 + (7 / 1000 + 2 * T) * r ^ 2 := by
    have ht := mul_pos (qp q1) hr; have tr := mul_le_of_le_one_left hr.le q2
    have u0 : w4_ur (q * r) Z 0 ≤ 1 / 2500 * Q q := by
      have cr : 0 ≤ 101 / r ^ 2 := div_nonneg (by norm_num1) r2.le
      have i0 := (w4_ic (s := Ioo 0 r) measure_Ioo_lt_top.ne (2 * L)).indicator (t := Iic (r ^ 2))
        measurableSet_Iic
      have i2 := w4_ic (s := Ioo 0 r) measure_Ioo_lt_top.ne (1 / 101)
      have j0 := w4_jO (a := 0) (b := r) ((cG 1).1.const_mul (2 : ℂ)).norm fun u k => (abs_norm
        _).trans_le (by
          rw [norm_mul, Complex.norm_ofNat]
          exact w4_ml zero_le_two (((cG 1).2 u k).trans (le_max_right 0 L)))
      have b := w4_il measurableSet_Ioo j0 (i0.add i2) (w4_ri hr (cG 1).1 (cG 1).2) 1 (101 / r ^
        2) fun u k => by
          dsimp only [Pi.add_apply]; rw [norm_mul, Complex.norm_ofNat, one_mul]
          by_cases l : u ≤ r ^ 2
          · rw [indicator_of_mem (mem_Iic.mpr l)]
            linarith only [(cG 1).2 u k, mul_nonneg cr (mul_nonneg k.1.le (sq_nonneg ‖w4_cf G 1
              u‖))]
          · rw [indicator_of_notMem (show u ∉ Iic (r ^ 2) from l), zero_add]
            have g := w4_ml cr (w4_mr (sq_nonneg ‖w4_cf G 1 u‖) (lt_of_not_ge l).le)
            rw [← mul_assoc, div_mul_cancel₀ _ r2.ne'] at g
            linarith only [sq_nonneg (101 * ‖w4_cf G 1 u‖ - 1), g]
      change _ ≤ 1 * (∫ u in Ioo 0 r, (Iic (r ^ 2)).indicator (fun _ => 2 * L) u + 1 / 101) + _
        at b; rw [one_mul, integral_add i0 i2, setIntegral_indicator measurableSet_Iic,
        show Ioo 0 r ∩ Iic (r ^ 2) = Ioc 0 (r ^ 2) from ext fun _ => ⟨fun g => ⟨g.1.1, g.2⟩,
          fun g => ⟨⟨g.1, g.2.trans_lt (by rw [sq]; linarith only [w4_mr hr.le rr, hr])⟩, g.2⟩⟩]
            at b
      simp only [setIntegral_const, smul_eq_mul, Measure.real_def, volume_Ioc, volume_Ioo,
        sub_zero, ENNReal.toReal_ofReal r2.le, ENNReal.toReal_ofReal hr.le] at b
      have ig : 101 / r ^ 2 * (∫ u in Ioo 0 r, u * ‖w4_cf G 1 u‖ ^ 2) ≤ 101 / 10 ^ 7 * r :=
        ((w4_ml cr ((le_mul_of_one_le_left (setIntegral_nonneg measurableSet_Ioo fun _ k =>
          mul_nonneg k.1.le (sq_nonneg _))
            (by linarith only [w4_p3])).trans (gB 1))).trans_eq
            (by dsimp only [ep]; rw [div_mul_div_comm, show 101 * r ^ 6 = r ^ 2 * (101 * r ^ 4)
              by ring1, mul_div_mul_left _ _ r2.ne']; ring1)).trans
          (w4_ml (by norm_num1) (mul_le_of_le_one_left hr.le (pow_le_one₀ (n := 3) hr.le (rr.trans
            (by norm_num1)))))
      have cb x (k : x ∈ Ioo 0 r) : ‖w4_cf Z 0 x‖ ≤ r / 50 := (show w4_cf Z 0 x = ∫ u in Ioo 0 x,
        2 * w4_cf G 1 u from ((md 0).1 x ⟨k.1.le, k.2.le⟩).trans (setIntegral_congr_fun
          measurableSet_Ioo fun u m => by
            have e := (md 0).2 u ⟨m.1, m.2.trans k.2⟩; simp [m.1.ne', sub_eq_zero] at e
            simp [e, two_mul])) ▸ (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_set j0 (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _
          (Ioo_subset_Ioo_right k.2.le))).trans (by linarith only [b, ig, hr, w4_mr hr.le Lr,
            (by ring1 : r ^ 2 * (2 * L) = 2 * (L * r * r))]))
      have h1 := setIntegral_mono_on (w4_ri ht (cZ 0).1 fun x m => cb x ⟨m.1, m.2.trans_le tr⟩)
        ((w4_jO measurable_id' fun _ m => (Real.norm_of_nonneg m.1.le).trans_le m.2.le).mul_const
        ((r / 50) ^ 2)) measurableSet_Ioo fun x m => w4_ml m.1.le (w4_sq (norm_nonneg _) (cb x
        ⟨m.1, m.2.trans_le tr⟩))
      rw [integral_mul_const, show (∫ x in Ioo 0 (q * r), x) = (q * r) ^ 2 / 2 by
        simpa [one_add_one_eq_two] using w4_ip ht.le 1] at h1
      exact (w4_ml w4_p2.le h1).trans_eq (by dsimp only [P, Q]; ring1)
    set a2 := 2 * (q * r) ^ 2; have ap := mul_nonneg zero_le_two (sq_nonneg (q * r))
    have zB := (w4_hl (w4_ps ht Zc.measurable fun w m => Zb w (bm q2 m)) ((((hasSum_ite_eq (0 : ℤ)
      (w4_ur (q * r) Z 0)).add (hasSum_ite_eq 1 (w4_ur (q * r) Z 1))).add (((Equiv.subRight
      1).hasSum_iff.mpr (pF.sub (hasSum_ite_eq 0 (w4_ur r F 0)))).mul_left a2)).add
          (((Equiv.addRight 1).hasSum_iff.mpr pG).mul_left 2)) fun m => by
        simp only [Function.comp_apply, Equiv.coe_addRight, Equiv.subRight_apply]
        by_cases h : m = 0 ∨ m = 1
        · rcases h with rfl | rfl <;> simp only [↓reduceIte, zero_ne_one, one_ne_zero, zero_sub,
            sub_self, sub_zero, mul_zero, add_zero, zero_add, one_add_one_eq_two,
            show (-1 : ℤ) ≠ 0 by omega] <;>
            linarith only [mul_nonneg ap (w4_un r F (-1)), w4_un r G 1, w4_un r G 2]
        · obtain ⟨m0, m1⟩ := not_or.mp h
          simp only [m0, m1, sub_ne_zero.mpr m1, ↓reduceIte, sub_zero, zero_add]
          exact ((w4_ml w4_p2.le ((mb ht tr m).1 m0)).trans_eq
            (by rw [mul_add, mul_left_comm (2 * π), mul_left_comm (2 * π)])).trans (add_le_add
            (w4_ml ap (w4_ms hr tr (cF _).1 (cF _).2)) (mul_le_mul
            (by linarith only [(w4_sq ht.le tr).trans r9, r2]) (w4_ms hr tr (cG _).1
              (cG _).2) (w4_un _ G _) zero_le_two))).trans
      (by linarith only [u0, (abs_le.mp (u1 q1 q2)).2, IG, eB q1, (w4_ml ap fS
        ).trans_eq (by dsimp [P, Q]; ring1 : a2 * _ = (2 * T + 21 / 5000 * r ^ 2) * Q q),
        (w4_mr (Qp q) r9).trans_eq (mul_comm _ _), Qp q] :
        _ ≤ P q * (d 0 * q ^ 2 * r ^ 2 / 2) + (1 / 400 + 2 * T) * Q q)
    have bq := bm q2
    have f1 := w4_il measurableSet_ball (iS.mono_set bq) (i1 q) (iZ.mono_set bq) 1 (20001 / 40000)
      fun w h => by
        unfold w4_sc; linarith only [w4_mr (sq_nonneg ‖Z w‖)
          ((w4_sq (norm_nonneg _) (Zb w (bq h))).trans (by norm_num1 : _ ≤ (1 / 2500 : ℝ)))]
    rw [j1 (qp q1).le, one_mul]
      at f1; refine le_of_mul_le_mul_left ?_ (mul_pos pi_pos (sq_pos_of_pos ht))
    linarith only [f1, zB, (neg_le_abs _).trans (c2 q1 q2), w4_mr (Qp q) (dq (qp q1).le q2), Qp q,
      mul_nonneg (show 0 ≤ T from sub_nonneg.mpr (ds.le_tsum 0 fun k _ => dn k)) (Qp q),
      (by dsimp [Q]; ring1 : P q * (d 0 * q ^ 2 * r ^ 2 / 2) = 1 / 2 * (d 0 * q ^ 2 * Q q)),
      (by dsimp [Q]; ring1 : P q * (1 + d 0 * q ^ 2 * r ^ 2 / 4 + (7 / 1000 + 2 * T) * r ^ 2) =
        P q + (1 / 4 * (d 0 * q ^ 2) + 7 / 1000 + 2 * T) * Q q)]
  have q4 : (0 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 := by norm_num
  have s6 := w4_dq dn ds (q := 1 / 16) (by norm_num1) (by norm_num1)
  have ch (b c v : ℝ) (j : ℕ) (h : ∀ k, -1 + b * (1 / 4) ^ k + c * (1 / 16) ^ k ≤ if k = j then v
    else 0) : -(∑' k, d k) + b * (∑' k, d k * (1 / 4) ^ k) + c * (∑' k, d k * (1 / 16) ^ k) ≤ v *
    d j := by
    have s2 := (w4_dq dn ds q4.1 q4.2).mul_left b; have s4 := s6.mul_left c
    rw [← tsum_neg, ← tsum_mul_left, ← tsum_mul_left, ← ds.neg.tsum_add s2, ← (ds.neg.add
      s2).tsum_add s4]
    exact (((ds.neg.add s2).add s4).tsum_le_tsum (fun k => (by ring1 : _ = (-1 + b * (1 / 4) ^ k +
      c * (1 / 16) ^ k) * d k).trans_le ((w4_mr (dn k) (h k)).trans (by
        split_ifs with e <;> simp [e]))) (hasSum_ite_eq j _).summable).trans_eq (tsum_ite_eq j _)
  have c0 := ch 4 0 3 0 fun k => by
    rcases k with _ | k; · norm_num
    simpa using w4_ml zero_lt_four.le (pow_le_pow_of_le_one q4.1 q4.2 (by omega : 1 ≤ _))
  have v1 := ub q4.2 le_rfl; have v4 := ub le_rfl q4.2
  simp only [one_pow, mul_one] at v1; rw [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num1] at v4
  rw [add_mul, mul_assoc] at v1 v4
  have tl : T * r ^ 2 ≤ 1 / 10 ^ 5 * r ^ 2 := w4_mr r2.le ((show T ≤ 6 * r ^ 2 by
    dsimp only [T] at v1 ⊢; linarith only [c0, v1, h2, w4_mr r2.le d2,
      w4_mr r2.le ((sub_le_self _ (dn 0)).trans dS), r2]).trans (by linarith only [r9]))
  have b0 : 1 - r ^ 2 / 50 ≤ d 0 := by linarith only [c0, v1, tl, h2, r2]
  have u0 : d 0 ≤ ∑' k, d k * (1 / 16) ^ k := by
    simpa using s6.le_tsum 0 fun k _ => mul_nonneg (dn k) (pow_nonneg (by norm_num1) k)
  have c1 := ch 13 (-12) (3 / 2) 1 fun k => by
    rcases k with _ | _ | k; · norm_num
    · norm_num
    · set x : ℝ := (1 / 4) ^ (k + 2)
      have p : x ≤ 1 / 16 := (pow_le_pow_of_le_one q4.1 q4.2 (Nat.le_add_left 2 k)).trans
        (by norm_num1)
      rw [if_neg (by omega), show (1 / 16 : ℝ) ^ (k + 2) = x ^ 2 by
        rw [sq, ← mul_pow]; congr 1; norm_num1]
      linarith only [mul_nonneg (by linarith only [p] : 0 ≤ 1 - x)
        (by linarith only [p] : 0 ≤ 1 - 12 * x)]
  dsimp only [T] at v1 tl
  have du : d 0 ≤ (1 + r ^ 2 / 40) ^ 2 := by
    linarith only [u0.trans v4, tl, w4_mr r2.le d2, sq_nonneg (r ^ 2), r2]
  have dt : (∑' k, d k) - d 0 ≤ 3 / 5 * r ^ 2 := by
    linarith only [v1, tl, b0, w4_mr r2.le d2, r2]
  have d1 : r ^ 2 / 10 ≤ d 1 := by
    linarith only [c1, v1, v4, tl, h2,
      w4_mr r2.le (show 99 / 100 ≤ d 0 by linarith only [b0, r9]), r2]
  have sp := ds.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at sp
  have de : d 1 = ‖a 1‖ ^ 2 * r ^ 2 / 2 := by simp [d, one_add_one_eq_two]
  have u0 : ‖a 0‖ ≤ 1 + r ^ 2 / 40 := w4_ls (add_nonneg zero_le_one (div_nonneg r2.le (by
    norm_num1))) (d0 ▸ du)
  have l1 : 2 / 5 ≤ ‖a 1‖ := w4_ls (norm_nonneg _) (le_of_mul_le_mul_right (by linarith only [d1,
    de, r2]) r2)
  have t0 : 0 ≤ ∑' k, d (k + 2) := tsum_nonneg fun k => dn (k + 2)
  have u1 : ‖a 1‖ ≤ 11 / 10 := w4_ls (by norm_num1) (le_of_mul_le_mul_right
    (by norm_num1; linarith only [sp, dt, de, t0, r2] : _ ≤ (11 / 10) ^ 2 * r ^ 2)
    r2)
  set s := r / 150; have hs : 0 < s := by positivity
  have sr : s ≤ r := div_le_self hr.le (by norm_num1)
  let K w := F w - (a 0 + a 1 * w)
  have Km : Measurable K := Fm.sub (measurable_const.add (measurable_const.mul measurable_id))
  have Kb w (q : w ∈ ball 0 s) := norm_sub_le_of_le (Fb w (ball_subset_ball sr q)) ((norm_add_le
    (a 0) (a 1 * w)).trans (add_le_add le_rfl ((norm_mul _ _).trans_le (w4_ml (norm_nonneg _)
    (mem_ball_zero_iff.mp q).le))))
  have iK := w4_qi Km Kb; set C := 1 / (5 * 10 ^ 12) * (π * r ^ 2)
  have IK : (∫ w in ball 0 s, ‖K w‖ ^ 2) ≤ 3 / (25 * 10 ^ 12) * (π * r ^ 4) + 2 * ep := (w4_hl
    (w4_ps hs Km Kb) (((w4_hs ds 2).mul_left C).add (((Equiv.addRight 2).hasSum_iff.mpr pG).mul_left
      2)) fun m => by
      have cK {x} (q : x ∈ Ioo 0 s) : w4_cf K m x = w4_cf F m x - ((if m = 0
          then a 0 else 0) + if m = 1 then a 1 * x else 0) := by
        have j (n : ℤ) c : IntervalIntegrable (fun t => c * w4_ei (n * t)) volume 0 (2 * π) :=
          ((w4_ec.comp (continuous_const_mul _)).const_mul c).intervalIntegrable 0 (2 * π)
        have ei (n : ℤ) (c : ℂ) : ((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in 0..2 * π, c * w4_ei (n * t)) =
            if n = 0 then c else 0 := by
          rw [intervalIntegral.integral_const_mul]; split_ifs with h
          · rw [h, Int.cast_zero, show (∫ t in 0..2 * π, w4_ei (0 * t)) = (2 * π : ℝ) by
              simp [w4_ei, real_smul], mul_left_comm,
              inv_mul_cancel₀ (ofReal_ne_zero.mpr w4_p2.ne'), mul_one]
          · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ((w4_de n t).div_const
              (n * I)).congr_deriv (by simp [h])) (by simpa using j n 1), w4_ep n]; simp [w4_ei]
        rw [w4_cf, intervalIntegral.integral_congr fun t _ => show _ = w4_ei (-m * t) * F (w4_pe x
          t) - (a 0 * w4_ei ((-m : ℤ) * t) + a 1 * x * w4_ei ((1 - m : ℤ) * t)) by
            simp only [K, w4_pe, Int.cast_neg, Int.cast_sub, Int.cast_one, sub_eq_add_neg (1 : ℝ),
              add_mul, one_mul, w4_ea]; ring1,
          intervalIntegral.integral_sub (w4_ii Fm (fun t => Fb _ (w4_pb q.1.le (q.2.trans_le sr) t))
            m) ((j (-m) _).add (j (1 - m) _)),
          intervalIntegral.integral_add (j (-m) _) (j (1 - m) _), mul_sub, mul_add, ei (-m),
          ei (1 - m), if_congr neg_eq_zero rfl rfl,
          if_congr (sub_eq_zero.trans eq_comm) rfl rfl]; rfl
      have uk (g : ℝ → ℂ) (e : ∀ x ∈ Ioo 0 s, w4_cf K m x = g x) : w4_ur s K m = _ :=
        congrArg (2 * π * ·) (setIntegral_congr_fun measurableSet_Ioo fun x q => by rw [e x q])
      dsimp only [Pi.add_apply, Function.comp_apply, Equiv.coe_addRight]; rw [Nat.cast_ofNat]
      by_cases hm : 2 ≤ m
      · set k := m.toNat; have hk : m = k := (Int.toNat_of_nonneg (by omega)).symm
        rw [if_pos hm, uk (w4_cf F m) fun x q => by
          rw [cK q]; simp [show m ≠ 0 by omega, show m ≠ 1 by omega], hk]
        have b := (le_abs_self _).trans (w4_da hr zero_lt_one hs sr (a k) k (cF k).1 (cF k).2)
        have p6 : 2 * (150⁻¹ : ℝ) ^ (2 * k + 2) ≤ 1 / (5 * 10 ^ 12) := by
          linarith only [pow_le_pow_of_le_one (a := (150⁻¹ : ℝ)) (by norm_num1) (by norm_num1)
            (show 6 ≤ 2 * k + 2 by omega)]
        rw [(mp k).1, show π * s ^ 2 * (‖a k‖ ^ 2 * s ^ (2 * k) / (k + 1)) = 150⁻¹ ^ (2 * k + 2) *
          (π * r ^ 2 * d k) by simp only [d, s, div_eq_inv_mul, mul_pow, pow_add]; ring1,
          one_mul, inv_one, one_add_one_eq_two] at b
        dsimp [C]; rw [mul_assoc]; linarith only [b, w4_mr (mul_nonneg pr.le (dn k)) p6]
      · rw [if_neg hm, mul_zero, zero_add]
        refine (?_ : _ ≤ _).trans (le_mul_of_one_le_left (w4_un r G (m + 2)) one_le_two)
        by_cases m0 : m < 0
        · exact (uk _ fun x q => by simp [cK q, m0.ne, show m ≠ 1 by omega]).trans_le
            ((w4_ms hr sr (cF m).1 (cF m).2).trans (mn m0))
        obtain ⟨k, rfl, hk⟩ : ∃ k : ℕ, m = k ∧ (k = 0 ∨ k = 1) := ⟨m.toNat, by omega⟩
        exact (uk (fun x => w4_cf F k x - a k * x ^ k) fun x q => by
          rw [cK q]; rcases hk with rfl | rfl <;> simp
          ).trans_le ((w4_ms hr sr ((cF k).1.sub (w4_pm _ k)) fun x q => norm_sub_le_of_le ((cF k).2
            x q) (w4_pk _ k x q)).trans_eq (mp k).1)).trans
      (add_le_add ((w4_ml (mul_nonneg (by norm_num1) (mul_nonneg pi_pos.le r2.le))
        (show ∑' k, d (k + 2) ≤ 3 / 5 * r ^ 2 by linarith only [sp, dt, dn 1])).trans_eq
        (by ring1)) (w4_ml zero_le_two IG))
  set t := r / 1000; have ht : 0 < t := by positivity
  have p1 : 0 < ‖a 1‖ := by linarith only [l1]
  let c : ℂ := -(2 * t : ℝ) * (a 0 / a 1)
  have rt : r ^ 2 ≤ 5 / 4 * t := by dsimp [t]; rw [sq]; linarith only [w4_mr hr.le rr]
  have bs : ball c t ⊆ ball 0 s := fun w q => mem_ball_zero_iff.mpr <| by
    have cb : ‖c‖ ≤ 21 / 4 * t := by
      rw [norm_mul, norm_neg, Complex.norm_of_nonneg (mul_nonneg zero_le_two ht.le), norm_div,
        ← mul_div_assoc, div_le_iff₀ p1]
      linarith only [w4_ml ht.le u0, w4_ml ht.le l1, w4_ml ht.le r9, ht]
    have m := mem_ball_iff_norm.mp q; dsimp [t, s] at m cb ⊢
    linarith only [sub_add_cancel w c ▸ norm_add_le (w - c) c, m, cb, hr]
  have br := bs.trans (ball_subset_ball sr)
  have t1 : 0 ≤ 1 - 2 * t := by dsimp [t]; linarith only [hr, rr]
  have ac : ‖a 0 + a 1 * c‖ ≤ 1 - 39 / 20 * t := by
    rw [show a 0 + a 1 * c = (1 - 2 * t : ℝ) * a 0 by
      rw [mul_left_comm, mul_div_cancel₀ _ (norm_pos_iff.mp p1)]; push_cast; ring1, norm_mul,
      Complex.norm_of_nonneg t1]; linarith only [w4_ml t1 u0, mul_nonneg ht.le r2.le, rt, ht]
  have lb := w4_il measurableSet_ball (w4_ic (s := ball c t) measure_ball_lt_top.ne (8 / 25 * t ^
    2)) (iK.mono_set bs) (iE.mono_set br) 1 1
    fun w q => by
      have pw := (by ring1 : a 0 + a 1 * c + a 1 * (w - c) = a 0 + a 1 * w) ▸ (norm_add_le _
        _).trans (add_le_add ac ((norm_mul _ _).trans_le (mul_le_mul u1 (mem_ball_iff_norm.mp q).le
          (norm_nonneg _) (by norm_num1))))
      have fn := sub_add_cancel (F w) (a 0 + a 1 * w) ▸ norm_add_le (K w) (a 0 + a 1 * w)
      linarith only [w4_sq (by positivity) (by linarith only [w4_s1 (Z w), fn, pw, ht] :
        4 / 5 * t ≤ ‖K w‖ + (w4_sc (Z w) - ‖F w‖)), sq_nonneg (‖K w‖ - (w4_sc (Z w) - ‖F w‖)),
        (by ring1 : (4 / 5 * t) ^ 2 = 16 / 25 * t ^ 2)]
  rw [setIntegral_const, smul_eq_mul, w4_vb c ht.le, one_mul, one_mul, show π * t ^ 2 * (8 / 25 * t
    ^ 2) = 8 / (25 * 10 ^ 12) * (π * r ^ 4) by dsimp [t]; ring1] at lb
  have r4 := pow_pos hr 4
  have k1 := (setIntegral_mono_set iK (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ bs)).trans IK
  have k2 := (setIntegral_mono_set iE (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ br)).trans IE
  set q : ℝ := 1 / (5 * 10 ^ 12)
  have s2 : 3 * q * r ^ 4 ≤ 3 * ep := ((w4_ml (c := q) (by positivity) (w4_mr r4.le w4_p3.le)).trans
    (le_of_add_le_add_left (a := 3 / 5 * q * (π * r ^ 4)) (((lb.trans (add_le_add k1 k2)).trans_eq
      (by dsimp [q]; ring1 : _ = 3 / 5 * q * (π * r ^ 4) + 3 * ep)).trans_eq'
        (by dsimp [q]; ring1)))).trans_eq' (by ring1)
  exact ((((by dsimp [ep]; ring1 : 3 * ep = 3 / 10 ^ 7 * (r ^ 2 * r ^ 4)).trans_le (w4_ml
    (by norm_num1) (w4_mr r4.le r9))).trans_eq (by ring1 : _ = 3 / (64 * 10 ^ 11) * r ^ 4)).trans_lt
      (mul_lt_mul_of_pos_right (by dsimp [q]; norm_num1) r4)).not_ge s2
private lemma w4_dg {R : ℕ} {s M : ℝ} {p} (hs : 0 < s) (hM : 1 ≤ M)
    (hMR : M ≤ R ^ 2 * s / 10 ^ 6) (hMRs : M * R * s ≤ 1 / 400) (hp : IsOrientedHexSphereMap R p)
    (hlip : ∀ u ∈ hexBall R, ∀ v ∈ hexBall R, HexAdj u v → ‖p u - p v‖ ≤ M * s) :
    1 / 10 ^ 13 * R ^ 6 * s ^ 4 ≤ hexStrainEnergy R s p := by
  let N : EuclideanSpace ℝ (Fin 3) := PiLp.single 2 2 1
  obtain ⟨e0, ho⟩ := exists_unit_perp (p (0, 0)) (hp.1 _ (w4_mb.mpr R.zero_le))
  obtain ⟨O, hO⟩ := onbOf3 ho; let q u := O.repr (p u)
  have p0 : q (0, 0) = N := by
    dsimp only [q]; rw [← vec3_two e0 (crossVec (p (0, 0)) e0) (p (0, 0)), ← hO 2]
    exact O.repr_self 2
  have Qt a b c : tripleProduct (q a) (q b) (q c) = tripleProduct (p a) (p b) (p c) := by
    let mt (g : Fin 3 → EuclideanSpace ℝ (Fin 3)) := Matrix.of (g · ·)
    have tp u v w : tripleProduct u v w = (mt ![u, v, w]).det := by
      simp [mt, Matrix.det_fin_three, tripleProduct]; ring1
    have h1 := EuclideanSpace.inner_eq_star_dotProduct (O 1) (O 1) ▸ orthonormal_iff_ite.mp
      O.orthonormal 1 1
    rw [tp, tp, show mt ![q a, q b, q c] = mt ![p a, p b, p c] *
      .of fun i j => O j i from Matrix.ext fun i _ => by fin_cases i <;> simp [mt, q,
        O.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply],
      Matrix.det_mul, show (Matrix.of fun i j => O j i).det = 1 by
        simp [dotProduct, Fin.sum_univ_three, hO, crossVec, Matrix.det_fin_three]
          at h1 ⊢; linarith only [h1], mul_one]
  have Qd x y : ‖q x - q y‖ = ‖p x - p y‖ := by rw [← map_sub, O.repr.norm_map]
  have hl u hu v hv d : ‖q u - q v‖ ≤ M * s := (Qd u v).trans_le (hlip u hu v hv d)
  have qn u (hu : u ∈ hexBall R) : ‖q u‖ = 1 := (O.repr.norm_map _).trans (hp.1 u hu)
  have Mp := zero_lt_one.trans_le hM; set K := M * s; have hK := mul_pos Mp hs
  have Rs : (R : ℝ) * s ≤ 1 / 400 := (le_mul_of_one_le_left (mul_nonneg R.cast_nonneg hs.le)
    hM).trans ((mul_assoc M _ s).symm ▸ hMRs)
  have RR : (20 : ℝ) ≤ R := by linarith only [hM, hMR, w4_ml R.cast_nonneg Rs]
  have rp : 0 < (R : ℝ) * s := mul_pos (by linarith only [RR]) hs
  set r := 49 / 100 * ((R : ℝ) * s); have hr : 0 < r := by positivity
  by_contra ng; have hE : hexStrainEnergy R s q ≤ 1 / 10 ^ 13 * R ^ 6 * s ^ 4 := by
    simpa only [hexStrainEnergy, Qd] using (lt_of_not_ge ng).le
  let z u := w4_sp (q u)
  have z0 : w4_sp N = 0 := Complex.ext_iff.mpr (by simp [w4_sp, N])
  have h2 {u} (hu : u ∈ hexBall R) : 0 < q u 2 ∧ ‖q u - N‖ ≤ 1 / 400 := by
    have nx {x y : ℤ} {n : ℕ} : hexNorm (x, y) ≤ n ↔ |x| ≤ n ∧ |y| ≤ n ∧ |x - y| ≤ n := by
      simp only [← Int.ofNat_le, w4_hn, max_le_iff]
    have d : ∀ n ≤ R, ∀ v, hexNorm v ≤ n → ‖q v - N‖ ≤ n * K := fun n => by
      induction n with
      | zero => rintro _ ⟨a, b⟩ h; simp only [nx, Nat.cast_zero, abs_nonpos_iff] at h
                simp [h.1, h.2.1, p0]
      | succ k ih =>
        rintro kR ⟨a, b⟩ hk; have lR := k.le_succ.trans kR
        by_cases h0 : hexNorm (a, b) ≤ k
        · exact (ih lR _ h0).trans (w4_mr hK.le (Nat.cast_le.mpr k.le_succ))
        obtain ⟨d, e, j, h⟩ : ∃ d e : ℤ, hexNorm (d, e) = 1 ∧ hexNorm (a - d, b - e) ≤ k := by
          simp only [nx, Nat.cast_add, Nat.cast_one, abs_le, not_and_or] at hk h0 ⊢
          rcases lt_trichotomy 0 a with _ | rfl | _
          · exact if _ : 0 < b then ⟨1, 1, rfl, by omega⟩ else ⟨1, 0, rfl, by omega⟩
          · exact if _ : 0 < b then ⟨0, 1, rfl, by omega⟩ else ⟨0, -1, rfl, by omega⟩
          · exact if _ : b < 0 then ⟨-1, -1, rfl, by omega⟩ else ⟨-1, 0, rfl, by omega⟩
        push_cast; linarith only [norm_sub_le_norm_sub_add_norm_sub (q (a, b)) (q (a - d, b - e)) N,
          hl _ (w4_mb.mpr (hk.trans kR)) _ (w4_mb.mpr (h.trans lR))
            (w4_js (by dsimp only [HexAdj]; rwa [sub_sub_cancel, sub_sub_cancel])), ih lR _ h]
    have b := (d _ (w4_mb.mp hu) u le_rfl).trans ((w4_mr hK.le (Nat.cast_le.mpr (w4_mb.mp
      hu))).trans
      (show (R : ℝ) * K ≤ 1 / 400 by rw [mul_left_comm, ← mul_assoc]; exact hMRs))
    have c := (PiLp.norm_apply_le (q u - N) 2).trans b
    simp only [N, PiLp.sub_apply, PiLp.single_apply, ↓reduceIte, Real.norm_eq_abs, abs_le] at c
    exact ⟨by linarith only [c.1], b⟩
  have hd {a b} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (a2 : 0 < a 2) (b2 : 0 < b
    2) : ‖w4_sp b - w4_sp a‖ ^ 2 = w4_sc (w4_sp a) * w4_sc (w4_sp b) * ‖b - a‖ ^ 2 ∧ ‖w4_sp b -
        w4_sp a‖ ≤ 2 * ‖b - a‖ := by
    have sc {x} (hx : ‖x‖ = 1) (x2 : 0 < x 2) : w4_sc (w4_sp x) ≤ 2 :=
      (w4_sr hx (neg_one_lt_zero.trans x2)).1.trans_le (div_le_self zero_le_two
      (le_add_of_nonneg_right x2.le))
    have e := mul_comm (w4_sc _) _ ▸ ((w4_sr hb (neg_one_lt_zero.trans b2)).2 ha
      (neg_one_lt_zero.trans a2)).1
    exact ⟨e, w4_ls (mul_nonneg zero_le_two (norm_nonneg _)) (e.trans_le ((w4_mr (sq_nonneg _)
      (mul_le_mul (sc ha a2) (sc hb b2) (w4_s0 _).le zero_le_two)).trans_eq (by ring1)))⟩
  have zb {u} (hu : u ∈ hexBall R) : ‖z u‖ ≤ 1 / 100 := by
    have k := (hd (a := N) (by simp [N]) (qn u hu) (by simp [N]) (h2 hu).1).2
    rw [z0, sub_zero] at k; linarith only [k, (h2 hu).2]
  have zl {u v} (hu : u ∈ hexBall R) (hv : v ∈ hexBall R) (d : HexAdj u v) : ‖z u - z v‖ ≤ 2 * K :=
    (hd (qn v hv) (qn u hu) (h2 hv).1 (h2 hu).1).2.trans (w4_ml zero_le_two (hl u hu v hv d))
  set Z := w4_pZ s z; set F := w4_pF false s z; set G := w4_pF true s z; have s2 := sq_pos_of_pos hs
  have bl {w} (hw : w ∈ ball 0 ((R : ℝ) * s / 2)) : (∀ v ∈ w4_cr ⌊(w4_lc s w).1⌋ ⌊(w4_lc s w).2⌋, v
    ∈ hexBall R) ∧ ‖Z w‖ ≤ 1 / 50 ∧ ∀ k, ‖w4_pF k s z w‖ ≤ 4 * M := by
    set u := (w4_lc s w).1; set v := (w4_lc s w).2
    have hq : u ^ 2 - u * v + v ^ 2 ≤ R ^ 2 / 4 := (show _ = ‖w‖ ^ 2 / s ^ 2 by
      rw [w4_ns, (w4_li hs w).1, (w4_li hs w).2, eq_div_iff s2.ne']
      linear_combination -(v * s) ^ 2 / 4 * w4_s3.2).trans_le ((div_le_iff₀ s2).mpr ((w4_sq
        (norm_nonneg w) (mem_ball_zero_iff.mp hw).le).trans_eq (by ring1)))
    have ab {t d c : ℝ} (a : |t - d| ≤ c) (o : 3 / 4 * d ^ 2 ≤ u ^ 2 - u * v + v ^ 2) (hc : c ≤ 2) :
      |t| ≤ R := ((sub_add_cancel t d ▸ abs_add_le (t - d) d).trans (add_le_add a (abs_le.mpr
      (abs_le_of_sq_le_sq'
        (by rw [mul_pow]; linarith only [o, hq, sq_nonneg (R : ℝ)] : d ^ 2 ≤ (3 / 5 * R) ^ 2)
        (mul_nonneg (by norm_num1) R.cast_nonneg))))).trans (by linarith only [RR, hc])
    have cr b (m : b ∈ w4_cr ⌊u⌋ ⌊v⌋) : b ∈ hexBall R := w4_mb.mpr <| by
      have fr (k : ℤ) t (o : k = ⌊t⌋ ∨ k = ⌊t⌋ + 1) : |(k : ℝ) - t| ≤ 1 := by
        rcases o with rfl | rfl <;> exact abs_le.mpr (by push_cast; exact
          ⟨by linarith only [Int.lt_floor_add_one t], by linarith only [Int.floor_le t]⟩)
      simp only [w4_cr, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at m
      have hx := fr b.1 u (by rcases m with h | h | h | h <;> simp [h.1])
      have hy := fr b.2 v (by rcases m with h | h | h | h <;> simp [h.2])
      exact_mod_cast (mod_cast w4_hn b.1 b.2 : (hexNorm b : ℝ) = max |(b.1 : ℝ)| (max |(b.2 : ℝ)|
        |(b.1 : ℝ) - b.2|)).trans_le (max_le (ab hx
        (by linarith only [sq_nonneg (u / 2 - v)]) one_le_two) (max_le
        (ab hy (by linarith only [sq_nonneg (u - v / 2)]) one_le_two)
        (ab (by simpa only [sub_sub_sub_comm, one_add_one_eq_two] using (abs_sub ((b.1 : ℝ) - u)
          (b.2 - v)).trans (add_le_add hx hy))
          (by linarith only [sq_nonneg (u + v)]) le_rfl)))
    have mc := cr; have j := w4_aj ⌊u⌋ ⌊v⌋
    simp only [w4_cr, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at mc
    refine ⟨cr, sub_zero (Z w) ▸ w4_qc s z w 0 fun b m => (sub_zero (z b)).symm ▸ (zb (cr b
      m)).trans (by norm_num1), fun k => ?_⟩
    unfold w4_pF; dsimp only; split_ifs <;> exact ((w4_wd hs _ _ 0).2.2.2.2 k).trans ((div_le_iff₀
      hs).mpr (by dsimp only [K] at zl; first
        | linarith only [zl mc.2.1 mc.1 j.1, zl mc.2.2.2 mc.2.1 j.2.2.2.1]
        | linarith only [zl mc.2.2.2 mc.2.2.1 j.2.2.2.2, zl mc.2.2.1 mc.1 j.2.1]))
  have rq : r < R * s / 2 := by dsimp [r]; linarith only [rp]
  have br {w} (h : w ∈ ball 0 r) := bl (ball_subset_ball rq.le h)
  have Zc := w4_Zc s z; set L := 4 * M
  have Fm := w4_Fm false s z; have Gm := w4_Fm true s z
  have Zb w (h : w ∈ ball 0 r) := (br h).2.1
  have Fb w h : ‖F w‖ ≤ L := (br h).2.2 false; have Gb w h : ‖G w‖ ≤ L := (br h).2.2 true
  have Lr : L * r ≤ 1 / 200 := by dsimp [L, r]; linarith only [hMRs]
  have iE : IntegrableOn (fun w => (‖F w‖ - w4_sc (Z w)) ^ 2) (ball 0 r) := by
    simpa only [Real.norm_eq_abs, sq_abs] using w4_qi (f := fun w => ‖F w‖ - w4_sc (Z w))
      (C := max 0 L + 2) (Fm.norm.sub (((Zc.norm.pow
      2).div_const 4).const_add 1).measurable) fun w h => (abs_sub _ _).trans (add_le_add ((abs_norm
      _).trans_le ((Fb w h).trans (le_max_right 0 L))) ((abs_of_pos (w4_s0 _)).trans_le
        (by unfold w4_sc; linarith only [(w4_sq (norm_nonneg _) (Zb w h)).trans
              (by norm_num1 : _ ≤ (1 / 2500 : ℝ))])))
  have iG := w4_qi Gm Gb; let g w := (‖F w‖ - w4_sc (Z w)) ^ 2 + ‖G w‖ ^ 2
  have gi := iE.add iG
  have tn u k : 0 ≤ w4_tE s q u k := by cases k <;> unfold w4_tE <;> positivity
  have K2 := sq_nonneg K; let B u := 228 * (w4_tE s q u false + w4_tE s q u true) + 6 * K ^ 2
  have sm : (∫ w in ball 0 r, g w) ≤ 4 * s ^ 2 * ∑ u ∈ w4_in R, B u := by
    let cl (u : ℤ × ℤ) := {w ∈ ball 0 r | ⌊(w4_lc s w).1⌋ = u.1 ∧ ⌊(w4_lc s w).2⌋ = u.2}
    have cm u : MeasurableSet (cl u) := measurableSet_ball.inter (((measurableSet_singleton
      u.1).preimage (w4_mf.comp (w4_lk s).measurable.fst)).inter ((measurableSet_singleton
      u.2).preimage (w4_mf.comp (w4_lk s).measurable.snd)))
    have nl : volume {w : ℂ | ¬ w4_ng s w} = 0 := by
      have ln (l : ℂ →ₗ[ℝ] ℝ) v (lv : l v ≠ 0) (n : ℤ) : volume {w | l w = n} = 0 := (show {w | l w
        = n} = (· + -((n : ℝ) / l v) • v) ⁻¹' (l.ker : Set ℂ) from ext fun w => by
          change l w = n ↔ l (w + -((n : ℝ) / l v) • v) = 0
          rw [map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ lv, add_neg_eq_zero]) ▸
          (measure_preimage_add_right _ _ _).trans
            (volume.addHaar_submodule _ fun h => lv (h ▸ trivial : v ∈ l.ker))
      let c := (√3 * s)⁻¹; let l1 := s⁻¹ • reCLM.toLinearMap + c • imCLM.toLinearMap
      let l2 := (2 * c) • imCLM.toLinearMap
      exact measure_mono_null (fun w f => mem_iUnion.mpr (not_not.mp fun h => f
        fun n => ⟨fun e => h ⟨n, .inl (.inl (by simp [← e, l1, c, w4_lc, div_eq_inv_mul]))⟩,
          fun e => h ⟨n, .inl (.inr (by rw [← e]; simp [l2, c, w4_lc, div_eq_inv_mul]; ring1))⟩,
          fun e => h ⟨n, .inr (by rw [← e]; simp [l1, l2, c, w4_lc, div_eq_inv_mul]; ring1)⟩⟩))
        (measure_iUnion_null fun n => measure_union_null (measure_union_null (ln l1 s
          (by simp [l1, hs.ne']) n) (ln l2 (c⁻¹ * I) (by simp [l2, c, hs.ne',
            w4_s3.1.ne']) n)) (ln (l1 - l2) s (by simp [l1, l2, hs.ne']) n))
    have un : ball 0 r = ⋃ u ∈ w4_in R, cl u := ext fun w => ⟨fun h => mem_iUnion₂.mpr ⟨_,
      Finset.mem_filter.mpr ⟨(br h).1 _ (Finset.mem_insert_self _ _), (br h).1⟩, h, rfl, rfl⟩,
      fun h => let ⟨_, _, m, _, _⟩ := mem_iUnion₂.mp h; m⟩
    have i' : IntegrableOn g (⋃ u ∈ w4_in R, cl u) := un ▸ gi; conv_lhs => rw [un]
    rw [integral_biUnion_finset _ (fun u _ => cm u) (fun _ _ _ _ ne => disjoint_left.mpr fun _ a b
      => ne (Prod.ext (a.2.1.symm.trans b.2.1) (a.2.2.symm.trans b.2.2))) fun _ h => i'.mono_set
      (subset_biUnion_of_mem h), Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => (setIntegral_mono_ae_restrict (gi.mono_set fun _ m => m.1)
      (w4_ic ((measure_mono fun _ m => m.1).trans_lt measure_ball_lt_top).ne _) ((ae_restrict_iff'
      (cm u)).mpr (mem_of_superset (compl_mem_ae_iff.mpr nl)
        fun w nw ⟨hw, ha, hb⟩ => ?_))).trans (by
      rw [setIntegral_const, smul_eq_mul]
      refine w4_mr (by have := tn u false; have := tn u true; positivity)
        (((measureReal_mono (show cl u ⊆ ball
          ⟨(u.1 - u.2 / 2) * s, u.2 * (√3 * s / 2)⟩ s from fun w ⟨_, a, b⟩ => ?_)
        measure_ball_lt_top.ne).trans_eq (w4_vb _ hs.le)).trans (w4_mr s2.le pi_le_four))
      rw [← a, ← b, mem_ball_iff_norm, ← sq_lt_sq₀ (norm_nonneg _) hs.le, w4_ns]
      have f (t : ℝ) : 0 ≤ t - ⌊t⌋ ∧ 0 < 1 - (t - ⌊t⌋) := ⟨sub_nonneg.mpr (Int.floor_le t),
        by linarith only [Int.lt_floor_add_one t]⟩
      obtain ⟨x0, x1⟩ := f (w4_lc s w).1; obtain ⟨y0, y1⟩ := f (w4_lc s w).2
      set x := (w4_lc s w).1 - ⌊(w4_lc s w).1⌋; set y := (w4_lc s w).2 - ⌊(w4_lc s w).2⌋
      exact ((by simp only [sub_re, sub_im, (w4_li hs w).1, (w4_li hs w).2, x, y]
                 linear_combination (y * s) ^ 2 / 4 * w4_s3.2 :
        _ = ((x - y / 2) ^ 2 + y ^ 2 * (3 / 4)) * s ^ 2).trans_lt
        (mul_lt_mul_of_pos_right (by
          linarith only [add_pos_of_pos_of_nonneg (mul_pos x1 (add_pos_of_pos_of_nonneg y1 x0))
            (mul_nonneg y0 y1.le), (by ring1 : (1 - x) * (1 - y + x) + y * (1 - y) =
              1 - ((x - y / 2) ^ 2 + y ^ 2 * (3 / 4)))]) s2)).trans_eq (one_mul _))
    have mc := (Finset.mem_filter.mp hu).2
    simp only [w4_cr, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at mc
    obtain ⟨m0, m1, m2, m3⟩ := mc; have j := w4_aj u.1 u.2
    have z2 : ‖z u - z u‖ ≤ 2 * K := by rw [sub_self, norm_zero]; positivity
    have zd := (w4_sd (by norm_num1) (by linarith only [zb m0, (br hw).2.1] : _ ≤ (1 / 25 :
      ℝ))).trans (w4_ml (by norm_num1) (norm_sub_rev (Z w) (z u) ▸
      w4_qc s z w (z u) fun v hv => by
        rw [ha, hb] at hv; simp only [w4_cr, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        exacts [z2, zl m1 m0 j.1, zl m2 m0 j.2.1, zl m3 m0 j.2.2.1]))
    have gw : g w ≤ 3 / 2 * ((‖F w‖ - w4_sc (z u)) ^ 2 + ‖G w‖ ^ 2) + K ^ 2 := by
      linarith only [(sq_abs _).symm.trans_le (w4_sq (abs_nonneg _) zd), K2, sq_nonneg ‖G w‖,
        sq_nonneg (‖F w‖ - w4_sc (z u) - 2 * (w4_sc (z u) - w4_sc (Z w)))]
    have ee {x y} (hx : x ∈ hexBall R) (hy : y ∈ hexBall R) (xy : HexAdj x y) (xu : ‖z x - z u‖ ≤ 2
      * K) : (‖z y - z x‖ / s - w4_sc (z u)) ^ 2 ≤ 3 / 2 * (‖q y - q x‖ / s - 1) ^ 2 + K ^ 2 / 100
      := by
      set c := √(w4_sc (z x) * w4_sc (z y)); set l := w4_sc (z u)
      have c0 := mul_nonneg (w4_s0 (z x)).le (w4_s0 (z y)).le
      have s1 {v} (h : v ∈ hexBall R) : w4_sc (z v) ≤ 11 / 10 := by
        unfold w4_sc; linarith only [w4_sq (norm_nonneg _) (zb h)]
      have mb {v k} (hv : v ∈ hexBall R) (hk : k ∈ hexBall R) :
          |(w4_sc (z v) - l) * w4_sc (z k)| ≤ 11 / 2000 * ‖z v - z u‖ := by
        rw [abs_mul, abs_of_pos (w4_s0 _)]
        exact (mul_le_mul (w4_sd (by norm_num1) (add_le_add (zb hv) (zb m0))) (s1 hk) (w4_s0 _).le
          (mul_nonneg (by norm_num1) (norm_nonneg _))).trans_eq (by ring1)
      have p2 : 2 ≤ c + l := (by norm_num1 : (2 : ℝ) ≤ 1 + 1).trans (add_le_add ((le_sqrt
        zero_le_one c0).mpr (by simpa using one_le_mul_of_one_le_of_one_le (w4_s1 _) (w4_s1 _)))
        (w4_s1 _))
      have m := ((w4_mr (abs_nonneg (c - l)) p2).trans_eq (by
        rw [← abs_of_pos (zero_lt_two.trans_le p2), ← abs_mul, ← sq_sub_sq, sq_sqrt c0]; congr 1
        ring1)).trans ((abs_add_le ((w4_sc (z x) - l) * _) ((w4_sc (z y) - l) * l)).trans
          (add_le_add (mb hx hy) (mb hy m0)))
      have vq := (norm_sub_le_norm_sub_add_norm_sub (z y) (z x) (z u)).trans
        (add_le_add (zl hy hx (w4_js xy)) xu)
      set X := ‖q y - q x‖ / s - 1
      rw [← sqrt_sq (norm_nonneg (z y - z x)), (hd (qn x hx) (qn y hy) (h2 hx).1 (h2 hy).1).1,
        sqrt_mul c0, sqrt_sq (norm_nonneg _), mul_div_assoc,
        show c * (‖q y - q x‖ / s) - l = c * X + (c - l) by dsimp [X]; ring1]
      linarith only [sq_nonneg (c * X - 5 * (c - l)), (mul_pow c X 2).trans_le (w4_mr (sq_nonneg X)
        ((sq_sqrt c0).trans_le (mul_le_mul (s1 hx) (s1 hy) (w4_s0 _).le (by norm_num1)))),
        sq_nonneg X, ((sq_abs _).symm.trans_le (w4_sq (abs_nonneg _)
          (by linarith only [m, xu, vq, hK] : |c - l| ≤ K / 50))).trans_eq
            (by ring1 : _ = K ^ 2 / 2500), K2]
    have tr (k : Bool) a b (ek : (a, b) = if k then ((u.1 + 1, u.2 + 1), (u.1, u.2 + 1))
        else ((u.1 + 1, u.2), (u.1 + 1, u.2 + 1))) (c : ℂ) (hc : ‖c‖ = 1)
        (ef : (F w * c + G w * star c) * s = z a - z u)
        (eg : (F w * c * w4_om + G w * star c * star w4_om) * s = z b - z u) : g w ≤ B u := by
      have ⟨ma, mb, po, aj, te⟩ : a ∈ hexBall R ∧ b ∈ hexBall R ∧ IsHexPosTriangle u a b ∧ (HexAdj u
        a ∧ HexAdj u b ∧ HexAdj a b) ∧ (‖q a - q u‖ / s - 1) ^ 2 + (‖q b - q u‖ / s - 1) ^ 2 + (‖q
            b - q a‖ / s - 1) ^ 2 = w4_tE s q u k := by
        cases k <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj ek
        · exact ⟨m1, m3, .inl ⟨rfl, rfl⟩, ⟨w4_js j.1, w4_js j.2.2.1, w4_js j.2.2.2.1⟩, rfl⟩
        · exact ⟨m3, m2, .inr ⟨rfl, rfl⟩, ⟨w4_js j.2.2.1, w4_js j.2.1, j.2.2.2.2⟩,
            by simp [w4_tE, norm_sub_rev (q (u.1, u.2 + 1))]⟩
      have uc {v} (h : v ∈ hexBall R) : w4_uc (q v) := ⟨qn v h, neg_one_lt_zero.trans (h2 h).1, (zb
        h).trans (by norm_num1)⟩
      have ht := w4_st (f := F w * c) (g := G w * star c) (uc m0) (uc ma) (uc mb) ((Qt u a b).symm
        ▸ hp.2 _ m0 _ ma _ mb po) hs (w4_s1 (z u)) ef eg
      simp only [norm_mul, norm_star, hc, mul_one] at ht
      have tk : w4_tE s q u k ≤ w4_tE s q u false + w4_tE s q u true := by
        cases k; exacts [le_add_of_nonneg_right (tn u true), le_add_of_nonneg_left (tn u false)]
      dsimp [B]; linarith only [gw, ht, ee m0 ma aj.1 z2, ee m0 mb aj.2.1 z2, ee ma mb aj.2.2
        (zl ma m0 (w4_js aj.1)), te, tk, tn u k, K2]
    rcases lt_or_gt_of_ne (fun e : (w4_lc s w).2 - u.2 = (w4_lc s w).1 - u.1 =>
      (not_not.mp nw (u.1 - u.2)).2.2 (by push_cast; linarith only [e])) with l | l
    · have wd := (w4_wd hs (z (u.1 + 1, u.2) - z u) (z (u.1 + 1, u.2 + 1) - z (u.1 + 1, u.2)) 0).2
      simp only [F, G, w4_pF, ha, hb, if_pos l.le, Prod.mk.eta] at tr
      exact tr false _ _ rfl 1 norm_one (by simpa only [mul_one, star_one] using wd.1)
        (by simpa only [mul_one, star_one, sub_add_sub_cancel'] using wd.2.1)
    · have wd := (w4_wd hs (z (u.1 + 1, u.2 + 1) - z (u.1, u.2 + 1)) (z (u.1, u.2 + 1) - z u) 0).2.2
      simp only [F, G, w4_pF, ha, hb, if_neg l.not_ge, Prod.mk.eta] at tr
      exact tr true _ _ rfl w4_om w4_on.2.2 (by simpa only [sub_add_sub_cancel] using wd.1)
        wd.2.1
  simp_rw [B, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at sm
  have Sc : ((w4_in R).card : ℝ) ≤ 5 * R ^ 2 :=
    (Nat.cast_le.mpr ((Finset.card_le_card fun _ m => (Finset.mem_filter.mp
      (Finset.mem_filter.mp m).1).1).trans_eq (show _ = (2 * R + 1) ^ 2 by
        rw [Finset.card_product, Int.card_Icc, ← sq]; congr 1; omega))).trans (by
          push_cast; linarith only [RR, sq_nonneg ((R : ℝ) - 3)])
  have b2 : ((w4_in R).card : ℝ) * (6 * K ^ 2) ≤ 3 / 10 ^ 11 * (R ^ 6 * s ^ 4) :=
    (mul_le_mul Sc (w4_ml (by norm_num1) ((mul_pow M s 2).trans_le (w4_mr s2.le (w4_sq Mp.le hMR))))
      (by positivity) (by positivity)).trans_eq (by ring1)
  have r6 : (R : ℝ) ^ 6 * s ^ 6 ≤ 86 * r ^ 6 := by
    rw [← mul_pow, mul_pow (49 / 100)]; linarith only [pow_pos rp 6]
  exact (w4_gs hr (by dsimp [r]; linarith only [Rs]) Lr Zc Fm Gm Zb Fb Gb
    (w4_md rq hs z (by simp [z, p0, z0])
    fun h => (bl h).2.2) iE ((integral_add iE iG).symm.trans_le (by
      linarith only [sm, w4_ml s2.le (w4_ts R s q), w4_ml s2.le hE, w4_ml s2.le b2, r6,
        pow_pos hr 6]))).elim
end w4_s

/-- Quantitative nonlinear discrete Gauss Theorema Egregium on the hexagonal lattice ball `H_R`:
every orientation-preserving discrete map `p : H_R -> S^2` whose lattice edges have length at most
`M * s` at reference scale `s > 0` (with `1 <= M <= R ^ 2 * s / 10 ^ 6` and `M * R * s <= 1 / 400`)
incurs quadratic edge-strain energy at least `10 ^ (-13) * R ^ 6 * s ^ 4`. -/
theorem discrete_gauss_theorema_egregium {R : ℕ} {s M : ℝ}
    {p : ℤ × ℤ → EuclideanSpace ℝ (Fin 3)}
    (hs : 0 < s) (hM : 1 ≤ M) (hMR : M ≤ (R : ℝ) ^ 2 * s / 10 ^ 6)
    (hMRs : M * (R : ℝ) * s ≤ 1 / 400)
    (hp : IsOrientedHexSphereMap R p)
    (hlip : ∀ u ∈ hexBall R, ∀ v ∈ hexBall R, HexAdj u v → ‖p u - p v‖ ≤ M * s) :
    (1 / 10 ^ 13 : ℝ) * (R : ℝ) ^ 6 * s ^ 4 ≤ hexStrainEnergy R s p :=
  w4_dg hs hM hMR hMRs hp hlip

section w5_s
open Finset Real Function Relation
private lemma w5_z {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
private lemma w5_7a (k : ℕ) : (0 : ℝ) < k.succ := Nat.cast_pos.mpr k.succ_pos
private lemma w5_x (k : ℕ) : (0 : ℝ) < 10 ^ k := pow_pos (w5_7a 9) k
private lemma w5_i (k : ℕ) : (0 : ℝ) < 1 / 10 ^ k := one_div_pos.mpr (w5_x k)
private lemma w5_y {a b} (h : a ≤ b) : (10 : ℝ) ^ a ≤ 10 ^ b :=
 pow_le_pow_right₀ (Nat.one_le_cast.mpr (w5_z rfl)) h
private lemma w5_V1 {a b c : ℝ} (h : a ≤ b) (d : 0 ≤ c) : c * a ≤ c * b :=
 mul_le_mul_of_nonneg_left h d
private lemma w5_V2 {a b c : ℝ} (h : a ≤ b) (d : 0 ≤ c) : a * c ≤ b * c :=
 mul_le_mul_of_nonneg_right h d
private lemma w5_h {P : Fin 6 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4) (f : P 5) :
  ∀ k, P k | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e | ⟨5, _⟩ => f
private lemma w5_p {z : ℤ} {n : ℕ} (h : z.natAbs ≤ n) : -(n : ℤ) ≤ z ∧ z ≤ n :=
 abs_le.mp (Int.natCast_natAbs z ▸ Nat.cast_le.mpr h)
private lemma w5_6a (a b c : Fin 6) :
  ((a.1 + 6 - b.1) % 6 + (b.1 + c.1) % 6) % 6 = (a.1 + c.1) % 6 := by
 rw [Nat.mod_add_mod, Nat.add_mod_mod, ← add_assoc,
  Nat.sub_add_cancel (b.2.le.trans (Nat.le_add_left 6 a.1)), add_right_comm, Nat.add_mod_right]
private lemma w5_5a {z : ℤ} {R : ℕ} (h : z.natAbs ≤ R) : let x := (z + (R + 1 : ℕ)).toNat
  1 ≤ x ∧ x ≤ 2 * R + 1 ∧ (z + 1 + (R + 1 : ℕ)).toNat = x + 1 ∧
   (z + -1 + (R + 1 : ℕ)).toNat = x - 1 := by
 obtain ⟨_, _⟩ := w5_p h; exact ⟨by omega, by omega, by omega, by omega⟩
private def w5_t (a b c : ℝ × ℝ) : ℝ :=
 (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
private def w5_d (k : Fin 6) : ℤ × ℤ :=
 if k.1 = 0 then (1, 0) else if k.1 = 1 then (1, 1) else if k.1 = 2 then (0, 1)
 else if k.1 = 3 then (-1, 0) else if k.1 = 4 then (-1, -1) else (0, -1)
private def w5_r (u : ℤ × ℤ) : ℤ × ℤ := (u.1 - u.2, u.1)
private def w5_k : ℕ → ℤ × ℤ → ℤ × ℤ
 | 0, u => u
 | k + 1, u => w5_r (w5_k k u)
private lemma w5_e (u : ℤ × ℤ) :
  hexNorm u = max (max u.1.natAbs u.2.natAbs) (u.1 - u.2).natAbs := by
 rcases u with ⟨a, b⟩; unfold hexNorm; dsimp only
 by_cases h : 0 ≤ a * b
 · rw [if_pos h]; rcases lt_or_eq_of_le h with hp | h0
   · rcases mul_pos_iff.mp hp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
   · rcases mul_eq_zero.mp h0.symm with rfl | rfl
     · rw [Int.natAbs_zero, zero_sub, Int.natAbs_neg, Nat.zero_max, max_self]
     · rw [Int.natAbs_zero, sub_zero, Nat.max_zero, max_self]
 · rw [if_neg h]; rcases mul_neg_iff.mp (lt_of_not_ge h) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
private lemma w5_l {u : ℤ × ℤ} {n} (h1 : u.1.natAbs ≤ n) (a : u.2.natAbs ≤ n)
  (h3 : (u.1 - u.2).natAbs ≤ n) : hexNorm u ≤ n := w5_e u ▸ max_le (max_le h1 a) h3
private lemma w5_1 (u : ℤ × ℤ) : u.1.natAbs ≤ hexNorm u :=
 w5_e u ▸ (le_max_left ..).trans (le_max_left ..)
private lemma w5_2 (u : ℤ × ℤ) : u.2.natAbs ≤ hexNorm u :=
 w5_e u ▸ (le_max_right ..).trans (le_max_left ..)
private lemma w5_3 (u : ℤ × ℤ) : (u.1 - u.2).natAbs ≤ hexNorm u := w5_e u ▸ le_max_right ..
private lemma w5_0 {u : ℤ × ℤ} : hexNorm u = 0 ↔ u = 0 :=
 ⟨fun h => Prod.ext (Int.natAbs_eq_zero.mp (Nat.le_zero.mp ((w5_1 u).trans_eq h)))
  (Int.natAbs_eq_zero.mp (Nat.le_zero.mp ((w5_2 u).trans_eq h))), fun h => h ▸ rfl⟩
private lemma w5_a (u v) : hexNorm (u + v) ≤ hexNorm u + hexNorm v :=
 w5_l ((Int.natAbs_add_le ..).trans (add_le_add (w5_1 u) (w5_1 v)))
  ((Int.natAbs_add_le ..).trans (add_le_add (w5_2 u) (w5_2 v)))
  ((add_sub_add_comm u.1 v.1 u.2 v.2) ▸
   (Int.natAbs_add_le ..).trans (add_le_add (w5_3 u) (w5_3 v)))
private lemma w5_b (u v) : hexNorm (u - v) ≤ hexNorm u + hexNorm v :=
 w5_l ((Int.natAbs_sub_le ..).trans (add_le_add (w5_1 u) (w5_1 v)))
  ((Int.natAbs_sub_le ..).trans (add_le_add (w5_2 u) (w5_2 v)))
  ((sub_sub_sub_comm u.1 v.1 u.2 v.2) ▸
   (Int.natAbs_sub_le ..).trans (add_le_add (w5_3 u) (w5_3 v)))
private lemma w5_R (u : ℤ × ℤ) : hexNorm (w5_r u) = hexNorm u :=
 le_antisymm (w5_l (w5_3 u) (w5_1 u)
   (by dsimp only [w5_r]; rw [sub_sub_cancel_left, Int.natAbs_neg]; exact w5_2 u))
  (w5_l (w5_2 (w5_r u)) (by
   have h := w5_3 (w5_r u); dsimp only [w5_r] at h
   rwa [sub_sub_cancel_left, Int.natAbs_neg] at h) (w5_1 (w5_r u)))
private lemma w5_n (k : ℕ) (u : ℤ × ℤ) : hexNorm (w5_k k u) = hexNorm u := by
 induction k with | zero => rfl | succ _ ih => exact (w5_R _).trans ih
private lemma w5_A (k : ℕ) (u v) : w5_k k (u + v) = w5_k k u + w5_k k v := by
 induction k with
 | zero => rfl
 | succ _ ih => rw [w5_k, ih]; exact Prod.ext (add_sub_add_comm ..) rfl
private lemma w5_C (a b : ℕ) (u : ℤ × ℤ) : w5_k a (w5_k b u) = w5_k (a + b) u := by
 induction a with
 | zero => rw [zero_add]; rfl
 | succ _ ih => rw [Nat.succ_add]; exact congrArg w5_r ih
private lemma w5_F (u : ℤ × ℤ) : w5_k 6 u = u :=
 Prod.ext (by dsimp only [w5_k, w5_r]; ring1) (by dsimp only [w5_k, w5_r]; ring1)
private lemma w5_q (k : ℕ) (j : Fin 6) :
  w5_k k (w5_d j) = w5_d ⟨(j.1 + k) % 6, Nat.mod_lt _ (w5_z rfl)⟩ := by
 induction k with
 | zero => exact congrArg w5_d (Fin.ext (Nat.mod_eq_of_lt j.2).symm)
 | succ k ih =>
  have hs : ∀ r : Fin 6, w5_r (w5_d r) = w5_d ⟨(r.1 + 1) % 6, Nat.mod_lt _ (w5_z rfl)⟩ :=
   w5_h rfl rfl rfl rfl rfl rfl
  rw [w5_k, ih, hs]; exact congrArg w5_d (Fin.ext (by
   dsimp only; rw [Nat.mod_add_mod, add_assoc]))
private lemma w5_U {u : ℤ × ℤ} : hexNorm u = 1 ↔ ∃ k : Fin 6, u = w5_d k := by
 refine ⟨fun h => ?_, fun ⟨k, hk⟩ => hk ▸
  w5_h (P := fun i => hexNorm (w5_d i) = 1) rfl rfl rfl rfl rfl rfl k⟩
 have r1 := (w5_1 u).trans_eq h; have r2 := (w5_2 u).trans_eq h
 have r3 := (w5_3 u).trans_eq h; rcases u with ⟨a, b⟩; dsimp only at r1 r2 r3
 rcases (by omega : a = -1 ∨ a = 0 ∨ a = 1) with rfl | rfl | rfl
 · rcases (by omega : b = -1 ∨ b = 0) with rfl | rfl; exacts [⟨4, rfl⟩, ⟨3, rfl⟩]
 · rcases (by omega : b = -1 ∨ b = 0 ∨ b = 1) with rfl | rfl | rfl
   · exact ⟨5, rfl⟩
   · cases h
   · exact ⟨2, rfl⟩
 · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
private lemma w5_K (u : ℤ × ℤ) :
  ∃ r : Fin 6, 0 ≤ (w5_k r.1 u).2 ∧ (w5_k r.1 u).2 ≤ (w5_k r.1 u).1 := by
 let P (k) := 0 ≤ (w5_k k u).2 ∧ (w5_k k u).2 ≤ (w5_k k u).1
 rcases (by dsimp only [P, w5_k, w5_r]; omega : P 0 ∨ P 1 ∨ P 2 ∨ P 3 ∨ P 4 ∨ P 5) with
  h | h | h | h | h | h
 exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩, ⟨5, h⟩]
private lemma w5_E {z : ℤ × ℤ} (g1 : 0 ≤ z.2) (g2 : z.2 ≤ z.1) : hexNorm z = z.1.natAbs :=
 (w5_l le_rfl (by omega) (by omega)).antisymm (w5_1 z)
private lemma w5_v {u : ℤ × ℤ} (hu : 1 ≤ hexNorm u) :
  ∃ v : ℤ × ℤ, HexAdj v u ∧ hexNorm v + 1 = hexNorm u := by
 obtain ⟨r, h1, c⟩ := w5_K u; set w := w5_k r.1 u
 have hw := (w5_E h1 c).symm.trans (w5_n r.1 u); have a : 1 ≤ w.1 := by omega
 let j : Fin 6 := if w.2 = 0 then 0 else 1; have b : hexNorm (w - w5_d j) = (w.1 - 1).natAbs := by
  by_cases h0 : w.2 = 0
  · rw [show j = 0 from if_pos h0]; exact w5_E (by change 0 ≤ w.2 - 0; omega)
     (by change w.2 - 0 ≤ w.1 - 1; omega)
  · rw [show j = 1 from if_neg h0]; exact w5_E (by change 0 ≤ w.2 - 1; omega)
     (by change w.2 - 1 ≤ w.1 - 1; omega)
 refine ⟨w5_k (6 - r.1) (w - w5_d j), ?_, by rw [w5_n, b]; omega⟩
 have hru : w5_k (6 - r.1) w = u :=
  (w5_C _ _ u).trans ((congrArg (w5_k · u) (Nat.sub_add_cancel r.2.le)).trans (w5_F u))
 change hexNorm (u - w5_k (6 - r.1) (w - w5_d j)) = 1
 rw [show u - w5_k (6 - r.1) (w - w5_d j) = w5_k (6 - r.1) (w5_d j) by
  rw [← hru]; set v := w - w5_d j
  rw [show w = v + w5_d j from (sub_add_cancel ..).symm, w5_A, add_sub_cancel_left], w5_q]
 exact w5_U.mpr ⟨_, rfl⟩
private lemma w5_u {R} {u : ℤ × ℤ} : u ∈ hexBall R ↔ hexNorm u ≤ R :=
 ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_product.mpr
  ⟨mem_Icc.mpr (w5_p ((w5_1 u).trans h)), mem_Icc.mpr (w5_p ((w5_2 u).trans h))⟩, h⟩⟩
private def w5_g {V} (G : SimpleGraph V) (v : V) : ℕ → V → Prop
 | 0, w => w = v
 | r + 1, w => w5_g G v r w ∨ ∃ x, w5_g G v r x ∧ G.Adj x w
private lemma w5_o {V} {G : SimpleGraph V} (v : V) : ∀ r, w5_g G v r v
 | 0 => rfl
 | _ + 1 => Or.inl (w5_o v _)
private lemma w5_m {V} {G : SimpleGraph V} {v w : V} {r₁ a} (h : r₁ ≤ a)
  (hw : w5_g G v r₁ w) : w5_g G v a w := by
 induction h with | refl => exact hw | step _ ih => exact Or.inl ih
private lemma w5_B {V} {G : SimpleGraph V} {u v w : V} {r₁ b} (d : w5_g G u r₁ v)
  (hw : w5_g G v b w) : w5_g G u (r₁ + b) w := by
 induction b generalizing w with
 | zero => exact hw ▸ d
 | succ _ c => exact hw.elim (fun h => Or.inl (c h)) fun ⟨x, hx, a⟩ => Or.inr ⟨x, c hx, a⟩
private lemma w5_Y {V} {G : SimpleGraph V} {u v : V} {r} (c : w5_g G u r v) : w5_g G v r u := by
 induction r generalizing v with
 | zero => exact c ▸ rfl
 | succ r b =>
  exact c.elim (fun h => Or.inl (b h)) fun ⟨x, d, a⟩ => by
   rw [← add_comm 1 r]; exact w5_B (r₁ := 1) (Or.inr ⟨v, rfl, a.symm⟩) (b d)
private lemma w5_L {V} {G : SimpleGraph V} {f : V → EuclideanSpace ℝ (Fin 3)} {L} (e : 0 ≤ L)
  (d : ∀ x y, G.Adj x y → ‖f x - f y‖ ≤ L) {v w : V} {r} (hw : w5_g G v r w) :
  ‖f w - f v‖ ≤ r * L := by
 induction r generalizing w with
 | zero => rw [hw, sub_self, norm_zero, Nat.cast_zero, zero_mul]
 | succ r b =>
  rw [Nat.cast_succ, add_one_mul]; exact hw.elim (fun h => le_add_of_le_of_nonneg (b h) e)
   fun ⟨x, c, a⟩ => (norm_sub_le_norm_sub_add_norm_sub (f w) (f x) (f v)).trans
    (by rw [add_comm, norm_sub_rev (f w)]; exact add_le_add (b c) (d x w a))
private lemma w5_H {z o0 : EuclideanSpace ℝ (Fin 3)} (a : ‖z‖ = 1) (hp : ‖o0‖ = 1) :
  inner ℝ z o0 = 1 - ‖z - o0‖ ^ 2 / 2 := by
 have h := norm_sub_sq_real z o0; rw [a, hp] at h; linarith only [h]
private noncomputable def w5_N (o3 o4 o0 x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
 (inner ℝ x o3 / inner ℝ x o0, inner ℝ x o4 / inner ℝ x o0)
private lemma w5_G {o3 o4 o0 x y} (ho : Orthonormal ℝ ![o3, o4, o0])
  (i : ‖x‖ = 1) (d : ‖y‖ = 1) (l : ‖x - o0‖ ≤ 1 / 10) (k : ‖y - o0‖ ≤ 1 / 10) :
  199 / 200 ≤ inner ℝ x o0 ∧ inner ℝ x o0 ≤ 1 ∧
   |(w5_N o3 o4 o0 x).1 - (w5_N o3 o4 o0 y).1| ≤ 3 * ‖x - y‖ ∧
   |(w5_N o3 o4 o0 x).2 - (w5_N o3 o4 o0 y).2| ≤ 3 * ‖x - y‖ :=
 have a : ‖o0‖ = 1 := ho.1 2
 have lo {z} (c : ‖z‖ = 1) (h : ‖z - o0‖ ≤ 1 / 10) : (199 / 200 : ℝ) ≤ inner ℝ z o0 := by
  linarith only [w5_H c a, pow_le_pow_left₀ (norm_nonneg _) h 2]
 have b {z f : EuclideanSpace ℝ (Fin 3)} (c : ‖z‖ = 1) (g : ‖f‖ = 1) : |inner ℝ z f| ≤ 1 :=
  (abs_real_inner_le_norm z f).trans_eq (by rw [c, g, mul_one])
 have xl := lo i l; have yl := lo d k
 have c9 := div_pos (w5_7a 198) (w5_7a 199); have xp := c9.trans_le xl
 have yp := c9.trans_le yl; have dp := mul_pos xp yp
 have di {f} (g : ‖f‖ = 1) : |inner ℝ x f - inner ℝ y f| ≤ ‖x - y‖ := by
  rw [← @inner_sub_left ℝ]; exact (abs_real_inner_le_norm _ _).trans_eq (by rw [g, mul_one])
 have lp {e} (j : ‖e‖ = 1) :
   |inner ℝ x e / inner ℝ x o0 - inner ℝ y e / inner ℝ y o0| ≤ 3 * ‖x - y‖ := by
  rw [div_sub_div _ _ xp.ne' yp.ne', abs_div, abs_of_pos dp, div_le_iff₀ dp,
   show inner ℝ x e * inner ℝ y o0 - inner ℝ x o0 * inner ℝ y e = inner ℝ y o0 *
    (inner ℝ x e - inner ℝ y e) - inner ℝ y e * (inner ℝ x o0 - inner ℝ y o0) by ring1]
  refine (abs_sub ..).trans ?_; rw [abs_mul, abs_mul]
  linarith only [mul_le_mul (b d a) (di j) (abs_nonneg _) zero_le_one,
   mul_le_mul (b d j) (di a) (abs_nonneg _) zero_le_one,
   w5_V1 ((by norm_num1 : (2 / 3 : ℝ) ≤ 199 / 200 * (199 / 200)).trans
    (mul_le_mul xl yl c9.le xp.le)) (norm_nonneg (x - y))]
 ⟨xl, (le_abs_self _).trans (b i a), lp (ho.1 0), lp (ho.1 1)⟩
private lemma w5_P {S A : Finset (EuclideanSpace ℝ (Fin 3))} (m : ∀ x ∈ S, ‖x‖ = 1)
  {t L} (d : 0 < t) (p : t ≤ L) (D : L ≤ 1 / 10)
  (sp0 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 10 ^ 10 : ℝ) * t ≤ ‖x - y‖)
  {o0} (g : ‖o0‖ = 1) (i : A ⊆ S)
  (k : ∀ x ∈ A, ‖x - o0‖ ≤ L) : (A.card : ℝ) ≤ 10 ^ 22 * (L / t) ^ 2 :=
 have ho := (exists_unit_perp o0 g).2; let o3 := (exists_unit_perp o0 g).1
 let r : ℝ := t / (3 * 10 ^ 10)
 have c : 0 < r := div_pos d (mul_pos (w5_7a 2) (w5_x 10))
 let M := ⌈L / r⌉₊; have hM := Nat.le_ceil (L / r)
 let q (x) : ℤ × ℤ := (⌊inner ℝ (x - o0) o3 / r⌋, ⌊inner ℝ (x - o0) (crossVec o0 o3) / r⌋)
 have hm (x) (f : x ∈ A) : q x ∈ Icc (-(M : ℤ)) M ×ˢ Icc (-(M : ℤ)) M := by
  have o {e} (w : ‖e‖ = 1) : ⌊inner ℝ (x - o0) e / r⌋ ∈ Icc (-(M : ℤ)) M := by
   have b := abs_le.mp (show |inner ℝ (x - o0) e / r| ≤ L / r by
    rw [abs_div, abs_of_pos c]; exact (div_le_div_iff_of_pos_right c).mpr
     (((abs_real_inner_le_norm _ e).trans_eq (by rw [w, mul_one])).trans (k x f)))
   exact mem_Icc.mpr ⟨Int.le_floor.mpr (by
    rw [Int.cast_neg, Int.cast_natCast]; exact (neg_le_neg hM).trans b.1),
    Int.le_of_lt_add_one (Int.floor_lt.mpr (by
     rw [Int.cast_add, Int.cast_natCast, Int.cast_one]
     exact (b.2.trans hM).trans_lt (lt_add_one _)))⟩
  exact mem_product.mpr ⟨o (ho.1 0), o (ho.1 1)⟩
 have v : Set.InjOn q A := fun x f y j l => not_not.mp fun B => by
  have n {e} (h : ⌊inner ℝ (x - o0) e / r⌋ = ⌊inner ℝ (y - o0) e / r⌋) :
    inner ℝ (x - y) e ^ 2 ≤ r ^ 2 := by
   refine sq_le_sq.mpr ((?_ : |inner ℝ (x - y) e| ≤ r).trans_eq (abs_of_pos c).symm)
   set a := inner ℝ (x - o0) e / r; let b := inner ℝ (y - o0) e / r
   have a1 := Int.floor_le a; have a2 := Int.lt_floor_add_one a; rw [h] at a1 a2
   rw [← div_le_one₀ c, ← abs_of_pos c, ← abs_div,
    show x - y = x - o0 - (y - o0) from (sub_sub_sub_cancel_right x y o0).symm,
    @inner_sub_left ℝ, sub_div, abs_le]
   exact ⟨neg_le_sub_iff_le_add.mpr ((Int.lt_floor_add_one b).le.trans (add_le_add_left a1 1)),
    sub_le_iff_le_add'.mpr (a2.le.trans (add_le_add_left (Int.floor_le b) 1))⟩
  have E : inner ℝ (x - y) o0 ^ 2 ≤ 1 / 100 * ‖x - y‖ ^ 2 := by
   have hs := add_nonneg (norm_nonneg (x - o0)) (norm_nonneg (y - o0))
   have hm := mul_le_mul (sub_sub_sub_cancel_right x y o0 ▸ abs_norm_sub_norm_le (x - o0) (y - o0))
    (by linarith only [k x f, k y j, D] : ‖x - o0‖ + ‖y - o0‖ ≤ 1 / 5) hs (norm_nonneg _)
   refine (sq_le_sq.mpr ((?_ : |inner ℝ (x - y) o0| ≤ 1 / 10 * ‖x - y‖).trans
    (le_abs_self _))).trans_eq (by ring1)
   rw [show inner ℝ (x - y) o0 = -(1 / 2) * ((‖x - o0‖ - ‖y - o0‖) * (‖x - o0‖ + ‖y - o0‖)) by
    rw [@inner_sub_left ℝ, w5_H (m x (i f)) g, w5_H (m y (i j)) g]; ring1,
    abs_mul, abs_mul, abs_of_nonneg hs, abs_neg, abs_of_pos one_half_pos]
   linarith only [hm]
  have ns := (onb_lin ho (inner ℝ (x - y) o3) (inner ℝ (x - y) (crossVec o0 o3))
   (inner ℝ (x - y) o0)).2.2.2
  rw [← onb_expand ho (x - y)] at ns
  have s : (1 / 10 ^ 20 : ℝ) * t ^ 2 ≤ ‖x - y‖ ^ 2 :=
   (by ring1 : _ = ((1 / 10 ^ 10 : ℝ) * t) ^ 2).trans_le
    (pow_le_pow_left₀ (mul_nonneg (w5_i 10).le d.le) (sp0 x (i f) y (i j) B) 2)
  have er : r ^ 2 = 1 / (9 * 10 ^ 20) * t ^ 2 := by dsimp only [r]; ring1
  have d1 := (n (congrArg Prod.fst l)).trans_eq er
  have d2 := (n (congrArg Prod.snd l)).trans_eq er
  linarith only [ns, d1, d2, E, s, sq_pos_of_pos d]
 have z : A.card ≤ (2 * M + 1) ^ 2 := (card_le_card_of_injOn q hm v).trans_eq
  (by rw [card_product, Int.card_Icc, show ((M : ℤ) + 1 - -M).toNat = 2 * M + 1 by omega, sq])
 have u : L / r = 3 * 10 ^ 10 * (L / t) := (div_eq_iff c.ne').mpr
  (by dsimp only [r]; rw [show 3 * (10 : ℝ) ^ 10 * (L / t) * (t / (3 * 10 ^ 10)) = L / t * t by
       ring1, div_mul_cancel₀ _ d.ne'])
 have C : 2 * (M : ℝ) + 1 ≤ 10 ^ 11 * (L / t) := by
  linarith only [(Nat.ceil_lt_add_one (div_nonneg (d.le.trans p) c.le)).le, u, (one_le_div d).mpr p]
 ((Nat.cast_le (α := ℝ).mpr z).trans_eq (by
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one])).trans
  ((pow_le_pow_left₀
  (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg M)) zero_le_one) C 2).trans_eq (by ring1))
private lemma w5_M (c o9 v w : EuclideanSpace ℝ (Fin 3)) (a b) :
  tripleProduct (a • c + b • o9) v w = a * tripleProduct c v w + b * tripleProduct o9 v w := by
 rw [← (crossVec_props v w _).2.2.1, ← (crossVec_props v w c).2.2.1,
  ← (crossVec_props v w o9).2.2.1, @inner_add_left ℝ, real_inner_smul_left, real_inner_smul_left]
private lemma w5_Q {o3 o0} (ho : Orthonormal ℝ ![o3, crossVec o0 o3, o0]) (a b c) :
  let o4 := crossVec o0 o3; tripleProduct (a.1 • o3 + a.2 • o4 + o0)
   (b.1 • o3 + b.2 • o4 + o0) (c.1 • o3 + c.2 • o4 + o0) = w5_t a b c :=
 let o4 := crossVec o0 o3; let ⟨k, j, _⟩ := crossVec_onb_eq ho
 let v (x : ℝ × ℝ) := x.1 • o3 + x.2 • o4 + o0
 have i (x : ℝ × ℝ) (y z) : tripleProduct (v x) y z =
   x.1 * tripleProduct o3 y z + x.2 * tripleProduct o4 y z + tripleProduct o0 y z := by
  have h := w5_M (x.1 • o3 + x.2 • o4) o0 y z 1 1
  rwa [one_smul, one_smul, one_mul, one_mul, w5_M] at h
 have ic := onb_lin ho c.1 c.2 1
 have tp {u y z} (h : crossVec u y = z) : tripleProduct (v c) u y = inner ℝ (v c) z :=
  (crossVec_props u y (v c)).2.2.1.symm.trans (congrArg _ h)
 have f {u y z} (h : crossVec y u = z) : tripleProduct (v c) u y = -inner ℝ (v c) z := by
  rw [← (crossVec_props u y (v c)).2.2.1, (crossVec_props y u o0).2.2.2.2.1, h, inner_neg_right]
 have e (u) : tripleProduct (v c) u u = 0 := (tripleProduct_cyclic u u (v c)).2.1.trans
  (CharZero.eq_neg_self_iff.mp (tripleProduct_cyclic u u (v c)).2.2)
 have d (x y z) := (tripleProduct_cyclic x y z).1.symm
 have g (u) : tripleProduct u (v b) (v c) = b.1 * tripleProduct (v c) u o3 +
   b.2 * tripleProduct (v c) u o4 + tripleProduct (v c) u o0 := by
  rw [d, i b, d o3, d o4, d o0]
 by
 change tripleProduct (v a) (v b) (v c) = _; rw [one_smul] at ic
 rw [i a, g o3, g o4, g o0, e, e, e, tp k, f k, tp j, f j, tp (rfl : _ = o4),
  f (rfl : _ = o4), ic.1, ic.2.1, ic.2.2.1]; unfold w5_t; ring1
private lemma w5_2a {r u1 v1 u2 v2 u3 v3 A B C D : ℝ} (rx : u1 ^ 2 + v1 ^ 2 = r)
  (ry : u2 ^ 2 + v2 ^ 2 = r) (rz : u3 ^ 2 + v3 ^ 2 = r)
  (eA : A = (u1 - u2) ^ 2 + (v1 - v2) ^ 2) (eB : B = (u2 - u3) ^ 2 + (v2 - v3) ^ 2)
  (eC : C = (u3 - u1) ^ 2 + (v3 - v1) ^ 2)
  (eD : D = (u2 - u1) * (v3 - v1) - (v2 - v1) * (u3 - u1)) : 4 * r * D ^ 2 = A * B * C := by
 have dp {a b c d s : ℝ} (h1 : a ^ 2 + b ^ 2 = r) (f : c ^ 2 + d ^ 2 = r)
   (h3 : s = (a - c) ^ 2 + (b - d) ^ 2) : 2 * (a * c + b * d) = 2 * r - s := by
  linear_combination h1 + f + h3
 have hD : 4 * D ^ 2 = 2 * A * B + 2 * B * C + 2 * C * A - A ^ 2 - B ^ 2 - C ^ 2 := by
  rw [eA, eB, eC, eD]; ring1
 set p := u1 * u2 + v1 * v2; set q := u2 * u3 + v2 * v3; set w := u3 * u1 + v3 * v1
 have e : 0 = 4 * (u1 ^ 2 + v1 ^ 2) * (u2 ^ 2 + v2 ^ 2) * (u3 ^ 2 + v3 ^ 2) +
  (2 * p) * (2 * q) * (2 * w) - (u1 ^ 2 + v1 ^ 2) * (2 * q) ^ 2 -
  (u2 ^ 2 + v2 ^ 2) * (2 * w) ^ 2 - (u3 ^ 2 + v3 ^ 2) * (2 * p) ^ 2 := by
  dsimp only [p, q, w]; ring1
 rw [rx, ry, rz, dp rx ry eA, dp ry rz eB, dp rz rx eC] at e; linear_combination r * hD - e
private lemma w5_V {S} (w : ∀ v ∈ S, ‖v‖ = 1)
  (mp : ∀ p ∈ facetsOf S, (S.filter fun v => inner ℝ v p.1 = p.2).card = 3)
  {t} (E : 0 < t) (H : 31250 * t ^ 2 ≤ 1 / 2)
  (l : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (1 / 10 ^ 10 : ℝ) * t ≤ ‖a - b‖)
  {x y z} {p}
  (J : IsPosFacet S x y z p) (F : 1 - 31250 * t ^ 2 ≤ p.2) :
  (1 / 10 ^ 33 : ℝ) * t ^ 2 ≤ tripleProduct x y z :=
 let ⟨hp, f, k, j, e, i, g, ps⟩ := J
 have bf := isPosFacet_basic mp ⟨hp, f, k, j, e, i, g, ps⟩
 have c : ‖p.1‖ = 1 := (mem_facetsOf_iff.mp hp).1
 have q : p.2 ≤ 1 := e ▸ (real_inner_le_norm x p.1).trans_eq (by rw [w x f, c, mul_one])
 let o6 := (exists_unit_perp p.1 c).1; let o7 := crossVec p.1 o6
 have of := (exists_unit_perp p.1 c).2
 let u1 := inner ℝ x o6; let v1 := inner ℝ x o7; let u2 := inner ℝ y o6
 let v2 := inner ℝ y o7; let u3 := inner ℝ z o6; let v3 := inner ℝ z o7; let r := 1 - p.2 ^ 2
 have c3 {v} (d : v ∈ S) (n : inner ℝ v p.1 = p.2) :
   inner ℝ v o6 ^ 2 + inner ℝ v o7 ^ 2 = r := by
  have h := (onb_lin of (inner ℝ v o6) (inner ℝ v o7) (inner ℝ v p.1)).2.2.2
  rw [← onb_expand of v, w v d, n, one_pow] at h; exact eq_sub_of_add_eq h.symm
 have rx := c3 f e; have ry := c3 k i; have rz := c3 j g
 have s {u v} (o : inner ℝ u p.1 = p.2) (d : inner ℝ v p.1 = p.2) :
   ‖u - v‖ ^ 2 = (inner ℝ u o6 - inner ℝ v o6) ^ 2 + (inner ℝ u o7 - inner ℝ v o7) ^ 2 := by
  have h := (onb_lin of (inner ℝ (u - v) o6) (inner ℝ (u - v) o7) (inner ℝ (u - v) p.1)).2.2.2
  rw [← onb_expand of (u - v), @inner_sub_left ℝ, @inner_sub_left ℝ, @inner_sub_left ℝ, o, d,
   sub_self, zero_pow two_pos.ne', add_zero] at h; exact h
 let A := ‖x - y‖ ^ 2; let B := ‖y - z‖ ^ 2; let C := ‖z - x‖ ^ 2
 let D := (u2 - u1) * (v3 - v1) - (v2 - v1) * (u3 - u1)
 have gm := w5_2a rx ry rz (s e i) (s i g) (s g e) (rfl : D = _)
 have G : ‖crossVec (y - x) (z - x)‖ = D := by
  have h1 : inner ℝ p.1 (crossVec (y - x) (z - x)) = ‖crossVec (y - x) (z - x)‖ := by
   conv_lhs => rw [bf.2.2.2.2.2.2]
   rw [inner_smul_right, real_inner_self_eq_norm_sq, c, one_pow, mul_one]
  rw [← h1, (crossVec_props _ _ _).2.2.1, (tripleProduct_cyclic (y - x) (z - x) p.1).2.1]
  have es {v} (d : inner ℝ v p.1 = p.2) :
    v - x = (inner ℝ v o6 - u1) • o6 + (inner ℝ v o7 - v1) • o7 := by
   conv_lhs => rw [onb_expand of v, onb_expand of x]
   rw [d, e, add_sub_add_right_eq_sub, add_sub_add_comm, ← sub_smul, ← sub_smul]
  have ob := crossVec_onb_eq of; have il := onb_lin of (u3 - u1) (v3 - v1) 0
  rw [zero_smul, add_zero] at il; rw [es i, es g, w5_M, ← (tripleProduct_cyclic o6 _ p.1).1,
   ← (tripleProduct_cyclic o7 _ p.1).1, ← (crossVec_props p.1 o6 _).2.2.1,
   ← (crossVec_props p.1 o7 _).2.2.1, (crossVec_props o7 p.1 p.1).2.2.2.2.1, ob.2.1,
   inner_neg_right, show crossVec p.1 o6 = o7 from rfl, il.1, il.2.1]
  dsimp only [D, u1, v1, u2, v2, u3, v3]; ring1
 have t3 := sq_pos_of_pos E
 have hs {u v} (o : u ∈ S) (d : v ∈ S) (h : u ≠ v) : (1 / 10 ^ 20 : ℝ) * t ^ 2 ≤ ‖u - v‖ ^ 2 :=
  (by ring1 : (1 / 10 ^ 20 : ℝ) * t ^ 2 = (1 / 10 ^ 10 * t) ^ 2).trans_le
   (pow_le_pow_left₀ (mul_nonneg (w5_i 10).le E.le) (l u o v d h) 2)
 have p0 := mul_nonneg (w5_i 20).le t3.le
 have K : (1 / 10 ^ 60 : ℝ) * t ^ 6 ≤ A * B * C := (by ring1 : _ = _ * _ * _).trans_le
  (mul_le_mul (mul_le_mul (hs f k bf.1) (hs k j bf.2.1) p0 (sq_nonneg _)) (hs j f bf.2.2.1)
   p0 (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
 have m : 1 / 2 ≤ p.2 := ((by norm_num1 : (1 / 2 : ℝ) ≤ 1 - 1 / 2).trans
  (sub_le_sub_left H 1)).trans F
 have I : 4 * r ≤ 250000 * t ^ 2 := by
  rw [show r = (1 - p.2) * (1 + p.2) by rw [mul_comm, ← sq_sub_sq, one_pow]]
  exact (w5_V1 (mul_le_mul (sub_le_comm.mp F) (add_le_add_right q 1)
   (add_nonneg zero_le_one (one_half_pos.le.trans m))
   (mul_nonneg (w5_7a 31249).le t3.le)) (by norm_num1)).trans_eq
   (by rw [mul_right_comm _ _ (1 + 1), ← mul_assoc, ← mul_assoc]; norm_num1; rfl)
 have L : (2 / 10 ^ 33 : ℝ) * t ^ 2 ≤ D := le_of_sq_le_sq (le_of_mul_le_mul_left
  ((by ring1 : _ = (1 / 10 ^ 60 : ℝ) * t ^ 6).trans_le ((K.trans
   (gm ▸ w5_V2 I (sq_nonneg D))).trans_eq (by ring1)))
  (mul_pos (w5_7a 249999) t3)) (G ▸ norm_nonneg _)
 by
 rw [← (crossVec_props y z x).2.2.1, show inner ℝ x (crossVec y z) = p.2 * D by
  rw [← G, mul_comm, ← e, ← inner_smul_right, ← bf.2.2.2.2.2.2, (crossVec_props y z x).2.2.2.2.2,
   inner_add_right, inner_sub_right,
   (crossVec_props y x x).2.1, (crossVec_props z x x).2.1, sub_zero, add_zero]]
 exact (by ring1 : (1 / 10 ^ 33 : ℝ) * t ^ 2 = (1 / 2) * (2 / 10 ^ 33 * t ^ 2)).trans_le
  (mul_le_mul m L (mul_nonneg (div_nonneg zero_le_two (w5_x 33).le) t3.le)
   (one_half_pos.le.trans m))
private def w5_8 {V} {G : SimpleGraph V} (c : ∀ u v, G.Adj u v → V) : Prop :=
 (∀ u v h, G.Adj v (c u v h)) ∧ (∀ u v h, G.Adj u (c u v h)) ∧
 (∀ u v h h', c v (c u v h) h' = u) ∧ (∀ u v h h', c (c u v h) u h' = v) ∧
 (∀ u i3 i4, G.Adj u i3 → G.Adj u i4 → ReflTransGen (fun a b => ∃ h, c u a h = b) i3 i4)
private def w5_c {V} {G : SimpleGraph V} {a : ∀ u v, G.Adj u v → V}
  (al : ∀ u v h, G.Adj u (a u v h)) (u : V) (x : {v : V // G.Adj u v}) : {v : V // G.Adj u v} :=
 ⟨a u x.1 x.2, al u x.1 x.2⟩
private lemma w5_j {V} {G : SimpleGraph V} {d : ∀ u v, G.Adj u v → V}
  (c : ∀ u v h, G.Adj u (d u v h)) (s) {a b : V} (h : a = b)
  (xa : {z : V // G.Adj a z}) (xb : {z : V // G.Adj b z}) (e : xa.1 = xb.1) :
  ((w5_c c a)^[s] xa).1 = ((w5_c c b)^[s] xb).1 := by subst h; rw [Subtype.ext e]
private lemma w5_f {V} {G : SimpleGraph V} {b : ∀ u v, G.Adj u v → V}
  (a : w5_8 b) (u) : Bijective (w5_c a.2.1 u) := by
 let g (y : {v : V // G.Adj u v}) : {v : V // G.Adj u v} := ⟨b y.1 u y.2.symm, a.1 y.1 u y.2.symm⟩
 exact bijective_iff_has_inverse.mpr ⟨g,
  fun x => Subtype.ext (a.2.2.2.1 u x.1 x.2 _), fun y => Subtype.ext (a.2.2.1 y.1 u y.2.symm _)⟩
private lemma w5_6 {V} [Fintype V] {G : SimpleGraph V} {w : ∀ u v, G.Adj u v → V}
  (d : w5_8 w) {u} (E : vertexDegree G u = 6) (x : {v : V // G.Adj u v}) :
  (w5_c d.2.1 u)^[6] x = x ∧ (∀ m, (w5_c d.2.1 u)^[m % 6] x = (w5_c d.2.1 u)^[m] x) ∧
   Injective (fun i : Fin 6 => (w5_c d.2.1 u)^[i.1] x) ∧
   Surjective (fun i : Fin 6 => (w5_c d.2.1 u)^[i.1] x) := by classical exact
 let f := w5_c d.2.1 u
 have g : Fintype.card {v : V // G.Adj u v} = 6 := by
  rw [Fintype.card_subtype, ← vertexDegree_eq_card_filter, E]
 have z {p} (hp : f^[p] x = x) (m : ℕ) : f^[m % p] x = f^[m] x := by
  have hm (q : ℕ) : f^[p * q + m % p] x = f^[m % p] x := by
   induction q with
   | zero => rw [mul_zero, zero_add]
   | succ q ih => rw [Nat.mul_succ, add_right_comm, iterate_add_apply, hp, ih]
  exact (Nat.div_add_mod m p ▸ hm (m / p)).symm
 have t : ∃ p, 1 ≤ p ∧ p ≤ 6 ∧ f^[p] x = x := by
  obtain ⟨i, j, A, F⟩ : ∃ i j : Fin 7, f^[i.1] x = f^[j.1] x ∧ i ≠ j :=
   not_not.mp fun h => absurd (Fintype.card_le_of_injective
    (fun i : Fin 7 => f^[i.1] x) fun i j e => not_not.mp fun ne => h ⟨i, j, e, ne⟩)
    (by rw [g, Fintype.card_fin]; exact Nat.not_succ_le_self 6)
  have k {a b : Fin 7} (h : a.1 < b.1) (e : f^[a.1] x = f^[b.1] x) :
    ∃ p, 1 ≤ p ∧ p ≤ 6 ∧ f^[p] x = x :=
   ⟨b.1 - a.1, Nat.sub_pos_of_lt h, (Nat.sub_le ..).trans (Nat.le_of_lt_succ b.2),
    (w5_f d u).1.iterate a.1 (by rw [← iterate_add_apply, Nat.add_sub_of_le h.le, e])⟩
  exact (lt_or_gt_of_ne (Fin.val_ne_of_ne F)).elim (fun h => k h A) fun h => k h A.symm
 let o0 := Nat.find t; let ⟨o, B, l⟩ := Nat.find_spec t
 have r : Surjective (fun i : Fin o0 => f^[i.1] x) := fun y => by
  have C {b : V} (h : ReflTransGen (fun p q => ∃ h, w u p h = q) x.1 b) :
    ∃ m, (f^[m] x).1 = b := by
   induction h with
   | refl => exact ⟨0, rfl⟩
   | @tail c _ _ g ih =>
    obtain ⟨m, hm⟩ := ih; obtain ⟨k, rfl⟩ := g
    exact ⟨m + 1, by rw [iterate_succ_apply', show f^[m] x = ⟨c, k⟩ from Subtype.ext hm]; rfl⟩
  obtain ⟨m, hm⟩ := C (d.2.2.2.2 u x.1 y.1 x.2 y.2)
  exact ⟨⟨m % o0, Nat.mod_lt _ o⟩, (z l m).trans (Subtype.ext hm)⟩
 have n : o0 = 6 := le_antisymm B
  (by have h := Fintype.card_le_of_surjective _ r; rwa [g, Fintype.card_fin] at h)
 have s : Surjective (fun i : Fin 6 => f^[i.1] x) := fun y =>
  let ⟨i, D⟩ := r y; ⟨⟨i.1, n ▸ i.2⟩, D⟩
 ⟨n ▸ l, z (n ▸ l), ((Fintype.bijective_iff_surjective_and_card _).mpr
  ⟨s, by rw [Fintype.card_fin, g]⟩).1, s⟩
private def w5_S {V} {G : SimpleGraph V} {c : ∀ u v, G.Adj u v → V}
  (b : w5_8 c) (a : ℤ × ℤ → V) (u : ℤ × ℤ) : Prop :=
 ∃ h0 : G.Adj (a u) (a (u + (1, 0))), ∀ k : Fin 6,
  a (u + w5_d k) = ((w5_c b.2.1 (a u))^[k.1] ⟨a (u + (1, 0)), h0⟩).1
private lemma w5_w {V} {G : SimpleGraph V} {c : ∀ u v, G.Adj u v → V}
  {b : w5_8 c} {a} {u v} (hs : w5_S b a u) (uv : HexAdj u v) :
  G.Adj (a u) (a v) := by
 obtain ⟨k, d⟩ := w5_U.mp uv; obtain ⟨e, h⟩ := hs
 rw [eq_add_of_sub_eq' d, h k]; exact ((w5_c b.2.1 (a u))^[k.1] ⟨_, e⟩).2
private lemma w5_T {V} {G : SimpleGraph V} {i : ∀ u v, G.Adj u v → V}
  {e : w5_8 i} {c} {u v w : ℤ × ℤ} (hs : w5_S e c u)
  (k : IsHexPosTriangle u v w) : ∃ h : G.Adj (c u) (c v), i (c u) (c v) h = c w := by
 rcases u with ⟨a, b⟩; obtain ⟨f, d⟩ := hs
 have g : (a, b) + (1, 0) = (a + 1, b) := Prod.ext rfl (add_zero b)
 have j : (a, b) + w5_d 1 = (a + 1, b + 1) := rfl
 have l : (a, b) + w5_d 2 = (a, b + 1) := Prod.ext (add_zero a) rfl
 rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
 · exact ⟨g ▸ f, (w5_j e.2.1 1 rfl ⟨c (a + 1, b), g ▸ f⟩ ⟨_, f⟩
    (congrArg c g.symm)).trans (j ▸ d 1).symm⟩
 · dsimp only; rw [← j, ← l]
   have h1 : G.Adj (c (a, b)) (c ((a, b) + w5_d 1)) := d 1 ▸ (w5_c e.2.1 (c (a, b)) ⟨_, f⟩).2
   exact ⟨h1, (w5_j e.2.1 1 rfl ⟨_, h1⟩ _ (d 1)).trans (d 2).symm⟩
private lemma w5_1a {V} [Fintype V] {G : SimpleGraph V} {m : ∀ u v, G.Adj u v → V}
  (a : w5_8 m) : let E := {p : V × V // G.Adj p.1 p.2}; let cf := w5_c a.2.1
  ∃ c d b g : E → E, (∀ e, (c e).1.1 = e.1.2) ∧ (∀ e, (d e).1.1 = ((cf e.1.1)^[3] ⟨e.1.2, e.2⟩).1) ∧
   (∀ e, G.Adj e.1.1 (c e).1.1 ∧ G.Adj e.1.1 (d e).1.1 ∧
    G.Adj e.1.1 (b e).1.1 ∧ G.Adj e.1.1 (g e).1.1) ∧ (∀ e, (b e).1.2 = (cf e.1.1 ⟨e.1.2, e.2⟩).1 ∧
    (b e).1.1 = (cf e.1.1 (cf e.1.1 ⟨e.1.2, e.2⟩)).1) ∧
   (∀ e, vertexDegree G e.1.2 = 6 → d (c e) = e ∧ b (c e) = c (b e)) ∧
   (∀ e, vertexDegree G e.1.1 = 6 → c (d e) = e) ∧ (∀ e, b (g e) = e) :=
 let E := {p : V × V // G.Adj p.1 p.2}; let cf := w5_c a.2.1
 let c (e : E) : E := let y := (cf e.1.2)^[3] ⟨e.1.1, e.2.symm⟩; ⟨(e.1.2, y.1), y.2⟩
 let d (e : E) : E := let y := (cf e.1.1)^[3] ⟨e.1.2, e.2⟩; ⟨(y.1, e.1.1), y.2.symm⟩
 let b (e : E) : E := let w := cf e.1.1 ⟨e.1.2, e.2⟩
  ⟨((cf e.1.1 w).1, w.1), (a.1 e.1.1 w.1 w.2).symm⟩
 let g (e : E) : E := let u := cf e.1.2 ⟨e.1.1, e.2.symm⟩
  ⟨(u.1, (cf e.1.2 u).1), a.1 e.1.2 u.1 u.2⟩
 have j (x y) (h : G.Adj x y) : cf y ⟨(cf x ⟨y, h⟩).1, a.1 x y h⟩ = ⟨x, h.symm⟩ :=
  Subtype.ext (a.2.2.1 x y h _)
 have k (x y) (h : G.Adj x y) :
  cf (cf x ⟨y, h⟩).1 ⟨x, (a.2.1 x y h).symm⟩ = ⟨y, (a.1 x y h).symm⟩ :=
  Subtype.ext (a.2.2.2.1 x y h _)
 ⟨c, d, b, g, fun _ => rfl, fun _ => rfl, fun e => ⟨e.2, ((cf e.1.1)^[3] ⟨e.1.2, e.2⟩).2,
   (cf e.1.1 (cf e.1.1 ⟨e.1.2, e.2⟩)).2, a.1 e.1.2 e.1.1 e.2.symm⟩,
  fun _ => ⟨rfl, rfl⟩, fun e i => ⟨Subtype.ext <| Prod.ext
   (by change ((cf e.1.2)^[3] ((cf e.1.2)^[3] _)).1 = _
       rw [← iterate_add_apply, (w5_6 a i _).1]) rfl, by
    let f := cf e.1.2; let X : {z // G.Adj e.1.2 z} := ⟨e.1.1, e.2.symm⟩
    let w := cf e.1.1 ⟨e.1.2, e.2⟩
    have l : f^[5] X = ⟨w.1, a.1 e.1.1 e.1.2 e.2⟩ := (w5_f a e.1.2).1
     (by change f^[6] X = f ⟨w.1, _⟩; rw [(w5_6 a i X).1]; exact (j e.1.1 e.1.2 e.2).symm)
    refine Subtype.ext (Prod.ext (congrArg (·.1) l) ?_); let w' := f (f^[3] X)
    have n : (cf w.1 ⟨e.1.2, (a.1 e.1.1 e.1.2 e.2).symm⟩).1 = w'.1 :=
     (w5_j a.2.1 1 (congrArg Subtype.val l.symm) _ ⟨e.1.2, (f w').2.symm⟩ rfl).trans
      (a.2.2.2.1 e.1.2 w'.1 w'.2 _)
    change w'.1 = (cf w.1 (cf w.1 (cf w.1 _))).1; rw [j e.1.1 w.1 w.2, k e.1.1 e.1.2 e.2, n]⟩,
  fun e i => Subtype.ext <| Prod.ext rfl
   (by change ((cf e.1.1)^[3] ((cf e.1.1)^[3] _)).1 = _
       rw [← iterate_add_apply, (w5_6 a i _).1]), fun e => by
   let u := cf e.1.2 ⟨e.1.1, e.2.symm⟩; have hw := j e.1.2 u.1 u.2
   refine Subtype.ext (Prod.ext ?_ (congrArg (·.1) hw))
   change (cf u.1 (cf u.1 _)).1 = e.1.1; rw [hw, k e.1.2 e.1.1 e.2.symm]⟩
private lemma w5_W {V} [Fintype V] {G : SimpleGraph V} {Z : ∀ u v, G.Adj u v → V}
  (o : w5_8 Z) {c} {R} (h6 : ∀ x, w5_g G c (7 * R) x → vertexDegree G x = 6)
  (hR : 8 ≤ R) : ∃ d : ℤ × ℤ → V, (∀ u, hexNorm u ≤ R → w5_g G c (hexNorm u) (d u)) ∧
   (∀ u v, hexNorm u ≤ R → HexAdj u v → G.Adj (d u) (d v)) ∧ (∀ u, hexNorm u ≤ R → w5_S o d u) :=
 let ⟨i3, y⟩ : ∃ i3, G.Adj c i3 := by
  classical
  obtain ⟨i3, h⟩ := card_pos.mp (by
   rw [← vertexDegree_eq_card_filter G c, h6 c (w5_o c _)]; exact w5_z rfl)
  exact ⟨i3, (mem_filter.mp h).2⟩
 let E := {p : V × V // G.Adj p.1 p.2}; let i8 : E := ⟨(c, i3), y⟩
 let cf := w5_c o.2.1; let S := R + 1
 let ⟨q, t, s, D, K, J, ad, u0, O, l6, ui⟩ := w5_1a o
 let ⟨a, Y, I, F, E6⟩ : ∃ a : ℕ → ℕ → E, a S S = i8 ∧ (∀ i j, a (i + 1) j = q (a i j)) ∧
   (∀ i j, i + j ≤ 4 * R + 2 → a i (j + 1) = s (a i j)) ∧
   (∀ i j, i + j ≤ 4 * R + 3 → vertexDegree G (a i j).1.1 = 6) := by
  have ib (g : E → E) (hg : ∀ e, G.Adj e.1.1 (g e).1.1) (k r) (e : E)
    (he : w5_g G c r e.1.1) : w5_g G c (r + k) (g^[k] e).1.1 := by
   induction k with
   | zero => exact he
   | succ k ih => rw [iterate_succ_apply']; exact Or.inr ⟨_, ih, hg _⟩
  have P (k) : w5_g G c k (t^[k] i8).1.1 := by
   have h := ib t (fun e => (ad e).2.1) k 0 i8 rfl; rwa [zero_add] at h
  let es := D^[S] (t^[S] i8); let a (i j : ℕ) : E := q^[i] (s^[j] es)
  have W (i j) : w5_g G c (2 * S + j + i) (a i j).1.1 :=
   ib q (fun e => (ad e).1) i _ _ (ib s (fun e => (ad e).2.2.1) j _ _
    (two_mul S ▸ ib D (fun e => (ad e).2.2.2) S S _ (P S)))
  have l (k) : s^[k] (D^[k] (t^[S] i8)) = t^[S] i8 := by
   induction k with
   | zero => rfl
   | succ k ih => rw [iterate_succ_apply, iterate_succ_apply' D, ui, ih]
  have hr (k) (H : k ≤ S) : q^[k] (t^[k] i8) = i8 := by
   induction k with
   | zero => rfl
   | succ k ih =>
    rw [iterate_succ_apply, iterate_succ_apply' t, l6 _ (h6 _ (w5_m
     ((Nat.lt_succ_iff.mp H).trans (Nat.le_mul_of_pos_left R (w5_z rfl))) (P k))), ih (le_of_lt H)]
  refine ⟨a, (congrArg (q^[S] ·) (l S)).trans (hr S le_rfl),
   fun i _ => iterate_succ_apply' q i _, fun i j h => ?_,
   fun i j h => h6 _ (w5_m (by omega) (W i j))⟩
  induction i with
  | zero => exact iterate_succ_apply' s j es
  | succ i ih =>
   dsimp only [a]; rw [iterate_succ_apply' q, iterate_succ_apply' q]
   change q (a i _) = s (q (a i j)); rw [ih ((add_le_add_left (Nat.le_succ i) j).trans h),
    ← (O _ (h6 _ (w5_m (r₁ := 2 * S + j + i + 1) (by omega) (Or.inr ⟨_, W i j, (a i j).2⟩)))).2]
 let b (z : ℤ) := (z + (R + 1 : ℕ)).toNat; let d (u : ℤ × ℤ) := (a (b u.1) (b u.2)).1.1
 have N (u : ℤ × ℤ) (l : hexNorm u ≤ R) : w5_S o d u := by
  have xp {z} (h : z.natAbs ≤ R) : 1 ≤ b z ∧ b z ≤ 2 * R + 1 ∧
   b (z + 1) = b z + 1 ∧ b (z + -1) = b z - 1 := w5_5a h
  obtain ⟨i1, i2, T, m1⟩ := xp ((w5_1 u).trans l)
  obtain ⟨U, j2, Q, m2⟩ := xp ((w5_2 u).trans l); set i := b u.1; set j := b u.2
  have M : b (u.1 + 0) = i := congrArg b (add_zero _)
  have L : b (u.2 + 0) = j := congrArg b (add_zero _)
  have C : i + j ≤ 4 * R + 2 := (add_le_add i2 j2).trans_eq
   (by rw [add_add_add_comm, ← two_mul, ← mul_assoc]; rfl)
  have B : d (u + (1, 0)) = (a i j).1.2 := by
   change (a (b (u.1 + 1)) (b (u.2 + 0))).1.1 = _; rw [T, L, I, K]
  refine ⟨B.symm ▸ (a i j).2, fun k => ?_⟩
  rw [show (⟨d (u + (1, 0)), _⟩ : {z // G.Adj (d u) z}) = ⟨(a i j).1.2, (a i j).2⟩
   from Subtype.ext B]
  set f := cf (a i j).1.1; let a0 : {z // G.Adj (a i j).1.1 z} := ⟨(a i j).1.2, (a i j).2⟩
  have U6 := E6 i j (Nat.le_succ_of_le C)
  have ha' : a i j = q (a (i - 1) j) := by rw [← I, Nat.sub_add_cancel i1]
  have A : (a i j).1.1 = (a (i - 1) j).1.2 := (congrArg (·.1.1) ha').trans (K _)
  have F3 : f^[3] a0 = ⟨(a (i - 1) j).1.1, A.symm ▸ (a (i - 1) j).2.symm⟩ :=
   Subtype.ext ((J _).symm.trans (congrArg (·.1.1) ((congrArg t ha').trans (O _ (A ▸ U6)).1)))
  match k with
  | ⟨0, _⟩ => exact B
  | ⟨1, _⟩ =>
   change (a (b (u.1 + 1)) (b (u.2 + 1))).1.1 = _; rw [T, Q, I, K, F i j C, (u0 _).1]; rfl
  | ⟨2, _⟩ =>
   change (a (b (u.1 + 0)) (b (u.2 + 1))).1.1 = _; rw [M, Q, F i j C, (u0 _).2]; rfl
  | ⟨3, _⟩ =>
   change (a (b (u.1 + -1)) (b (u.2 + 0))).1.1 = _; rw [m1, L]; exact (congrArg (·.1) F3).symm
  | ⟨4, _⟩ =>
   change (a (b (u.1 + -1)) (b (u.2 + -1))).1.1 = (f (f^[3] a0)).1; rw [m1, m2, F3]
   set em := a (i - 1) (j - 1); have b3 : a (i - 1) j = s em := Nat.sub_add_cancel U ▸
    F (i - 1) (j - 1) ((add_le_add (Nat.sub_le ..) (Nat.sub_le ..)).trans C)
   let w := cf em.1.1 ⟨em.1.2, em.2⟩
   exact ((w5_j o.2.1 1 (A.trans ((congrArg (·.1.2) b3).trans (u0 em).1)) _
    ⟨(cf em.1.1 w).1, o.1 _ w.1 w.2⟩ ((congrArg (·.1.1) b3).trans (u0 em).2)).trans
    (o.2.2.1 em.1.1 w.1 w.2 _)).symm
  | ⟨5, _⟩ =>
   change (a (b (u.1 + 0)) (b (u.2 + -1))).1.1 = (f^[5] a0).1; rw [M, m2]
   set em := a i (j - 1); have b3 : a i j = s em :=
    Nat.sub_add_cancel U ▸ F i (j - 1) ((add_le_add_right (Nat.sub_le ..) i).trans C)
   let w := cf em.1.1 ⟨em.1.2, em.2⟩; let r := cf em.1.1 w
   have be : (a i j).1.1 = r.1 := (congrArg (·.1.1) b3).trans (u0 em).2
   exact congrArg (·.1) ((w5_f o _).1 (Subtype.ext
    (((w5_j o.2.1 1 be ⟨em.1.1, be.symm ▸ r.2.symm⟩ ⟨em.1.1, r.2.symm⟩ rfl).trans
     ((o.2.2.2.1 em.1.1 w.1 w.2 _).trans ((congrArg (·.1.2) b3).trans (u0 em).1).symm)).trans
     (congrArg (·.1) (w5_6 o U6 a0).1.symm))))
  | ⟨n + 6, H⟩ => exact absurd H (not_lt_of_ge (Nat.le_add_left 6 n))
 have X (u v) (l : hexNorm u ≤ R) (uv : HexAdj u v) : G.Adj (d u) (d v) := w5_w (N u l) uv
 have G0 (m) (hm : m ≤ R) : ∀ u, hexNorm u = m → w5_g G c m (d u) := by
  induction m with
  | zero =>
   intro u l; change (a (b u.1) (b u.2)).1.1 = c; rw [w5_0.mp l]
   have e : b 0 = S := by dsimp only [b]; rw [zero_add]; exact Int.toNat_natCast S
   change (a (b 0) (b 0)).1.1 = c; rw [e, Y]
  | succ m ih =>
   intro u l; obtain ⟨w, wu, wn⟩ := w5_v (by rw [l]; exact Nat.succ_pos m)
   have hw := Nat.succ.inj (wn.trans l)
   exact Or.inr ⟨_, ih (le_of_lt hm) w hw, X w u (hw.trans_le (le_of_lt hm)) wu⟩
 ⟨d, fun u l => G0 _ l u rfl, X, N⟩
private lemma w5_D {x y : ℤ} {N : ℕ} (_ : x.natAbs ≤ N) (_ : y.natAbs ≤ N)
  (_ : (x - y).natAbs ≤ N) :
  let p := (2 * x - y) / 3; let q := (x + y) / 3
  hexNorm (p, q) ≤ N ∧ hexNorm (x - q - p, y + p - 2 * q) ≤ 1 :=
 ⟨w5_l (by omega) (by omega) (by omega), w5_l (by omega) (by omega) (by omega)⟩
private lemma w5_4a (k : Fin 6) (j : k ≠ 0) (d : ℤ × ℤ) :
  ∃ w, hexNorm w ≤ hexNorm d ∧ hexNorm (d + w5_k k.1 w - w) ≤ 1 := by
 have i (z : ℤ × ℤ) : hexNorm (z.2, z.1) = hexNorm z := by
  rw [w5_e, w5_e, max_comm z.2.natAbs, ← Int.natAbs_neg (z.2 - z.1), neg_sub]
 have c (m a b x y) (g : d.1 + (w5_k m (a, b)).1 - a = x) (h : d.2 + (w5_k m (a, b)).2 - b = y) :
   d + w5_k m (a, b) - (a, b) = (x, y) := Prod.ext g h
 match k with
 | ⟨0, _⟩ => exact (j rfl).elim
 | ⟨1, _⟩ => exact ⟨w5_r d, (w5_R d).le, (c 1 (d.1 - d.2) d.1 0 0
   (by dsimp only [w5_k, w5_r]; ring1) (by dsimp only [w5_k, w5_r]; ring1)).symm ▸ Nat.zero_le 1⟩
 | ⟨2, _⟩ =>
  obtain ⟨f, e⟩ := w5_D (w5_1 d) (w5_2 d) (w5_3 d); set p := (2 * d.1 - d.2) / 3
  set q := (d.1 + d.2) / 3; exact ⟨(p, q), f, (c 2 p q (d.1 - q - p) (d.2 + p - 2 * q)
   (by dsimp only [w5_k, w5_r]; ring1) (by dsimp only [w5_k, w5_r]; ring1)).symm ▸ e⟩
 | ⟨3, _⟩ =>
  have := w5_1 d; have := w5_2 d; have := w5_3 d; set p := d.1 / 2; set q := d.2 / 2
  exact ⟨(p, q), w5_l (by omega) (by omega) (by omega), (c 3 p q (d.1 - 2 * p) (d.2 - 2 * q)
   (by dsimp only [w5_k, w5_r]; ring1) (by dsimp only [w5_k, w5_r]; ring1)).symm ▸
    w5_l (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)⟩
 | ⟨4, _⟩ =>
  obtain ⟨f, e⟩ := w5_D (w5_2 d) (w5_1 d) (by rw [← Int.natAbs_neg, neg_sub]; exact w5_3 d)
  set p := (2 * d.2 - d.1) / 3; set q := (d.2 + d.1) / 3
  exact ⟨(q, p), (i _).symm.trans_le f, (c 4 q p (d.1 + p - 2 * q) (d.2 - q - p)
   (by dsimp only [w5_k, w5_r]; ring1) (by dsimp only [w5_k, w5_r]; ring1)).symm ▸
    (i (d.2 - q - p, d.1 + p - 2 * q)).trans_le e⟩
 | ⟨5, _⟩ => exact ⟨w5_k 5 d, (w5_n 5 d).le, (c 5 (w5_k 5 d).1 (w5_k 5 d).2 0 0
   (by dsimp only [w5_k, w5_r]; ring1) (by dsimp only [w5_k, w5_r]; ring1)).symm ▸ Nat.zero_le 1⟩
 | ⟨n + 6, hk⟩ => exact absurd hk (not_lt_of_ge (Nat.le_add_left 6 n))
private lemma w5_O {V} [Fintype V] {G : SimpleGraph V} {O : ∀ u v, G.Adj u v → V}
  (n : w5_8 O) {b} {R M} (h6 : ∀ u, hexNorm u ≤ R → vertexDegree G (b u) = 6)
  (l : ∀ u, hexNorm u + 1 ≤ R → w5_S n b u) {a o9 : ℤ × ℤ}
  (hM : hexNorm a + hexNorm o9 + 1 ≤ M) (h1 : hexNorm a + M + 1 ≤ R)
  (F : hexNorm o9 + M + 1 ≤ R) (C : b a = b o9) {w : ℤ × ℤ} (hw : hexNorm w ≤ M) :
  b (o9 + w) = b (a + w) :=
 have D {p o} {k j6 : Fin 6} (n1 : hexNorm p + 1 ≤ R) (n2 : hexNorm o + 1 ≤ R)
   (U : b o = b p) (ej : b (o + w5_k k.1 (w5_d j6)) = b (p + w5_d j6)) (j) :
   b (o + w5_k k.1 (w5_d j)) = b (p + w5_d j) := by
  obtain ⟨g, r⟩ := l p n1; obtain ⟨f, q⟩ := l o n2; let d := (j.1 + 6 - j6.1) % 6
  rw [w5_q, q, r, show (⟨(j.1 + k.1) % 6, _⟩ : Fin 6) = ⟨(d + (j6.1 + k.1) % 6) % 6,
   Nat.mod_lt _ (w5_z rfl)⟩ from Fin.ext (w5_6a j j6 k).symm]; dsimp only
  have W : (d + j6.1) % 6 = j.1 := by
   have h := w5_6a j j6 0; change (d + (j6.1 + 0) % 6) % 6 = (j.1 + 0) % 6 at h
   rwa [add_zero, add_zero, Nat.mod_eq_of_lt j6.2, Nat.mod_eq_of_lt j.2] at h
  rw [(w5_6 n (h6 o (le_of_lt n2)) ⟨_, f⟩).2.1, ← W, (w5_6 n (h6 p (le_of_lt n1)) ⟨_,
   g⟩).2.1, iterate_add_apply, iterate_add_apply]
  rw [w5_q, q, r] at ej; exact w5_j n.2.1 d U _ _ ej
 let ⟨k, X⟩ : ∃ k : Fin 6, ∀ j, b (o9 + w5_k k.1 (w5_d j)) = b (a + w5_d j) := by
  have n1 : hexNorm a + 1 ≤ R := (add_le_add_left (Nat.le_add_right _ M) 1).trans h1
  have n2 : hexNorm o9 + 1 ≤ R := (add_le_add_left (Nat.le_add_right _ M) 1).trans F
  obtain ⟨g, r⟩ := l a n1; obtain ⟨f, q⟩ := l o9 n2
  obtain ⟨k, Q⟩ := (w5_6 n (h6 o9 (le_of_lt n2)) ⟨_, f⟩).2.2.2 ⟨_, C ▸ g⟩
  refine ⟨k, D (j6 := 0) n1 n2 C.symm ?_⟩; rw [w5_q, q, r]; dsimp only
  rw [show ((0 : Fin 6).1 + k.1) % 6 = k.1 by
   change (0 + k.1) % 6 = _; rw [zero_add]; exact Nat.mod_eq_of_lt k.2]
  exact congrArg (·.1) Q
 have K (m) (hm : m ≤ M) : ∀ z, hexNorm z = m → b (o9 + w5_k k.1 z) = b (a + z) ∧
   (m + 1 ≤ M → ∀ j, b (o9 + w5_k k.1 z + w5_k k.1 (w5_d j)) = b (a + z + w5_d j)) := by
  induction m with
  | zero =>
   intro z c; rw [w5_0.mp c, w5_h (P := fun i => w5_k i.1 0 = 0) rfl rfl rfl rfl rfl rfl k,
    add_zero, add_zero]; exact ⟨C.symm, fun _ => X⟩
  | succ m ih =>
   intro z c; obtain ⟨v, y, L⟩ := w5_v (by rw [c]; exact Nat.succ_pos m)
   obtain ⟨j6, e⟩ := w5_U.mp y; have hzv := eq_add_of_sub_eq' e
   have iv := ih (le_of_lt hm) v (Nat.succ.inj (L.trans c))
   have I : b (o9 + w5_k k.1 z) = b (a + z) := by
    rw [hzv, w5_A, ← add_assoc, ← add_assoc]; exact iv.2 hm j6
   refine ⟨I, fun _ => ?_⟩; let jb : Fin 6 := ⟨(j6.1 + 3) % 6, Nat.mod_lt _ (w5_z rfl)⟩
   have E : w5_d j6 + w5_d jb = 0 :=
    w5_h (P := fun i => w5_d i + w5_d ⟨(i.1 + 3) % 6, Nat.mod_lt _ (w5_z rfl)⟩ = 0)
     rfl rfl rfl rfl rfl rfl j6
   have zM : hexNorm z ≤ M := c.trans_le hm
   refine D (j6 := jb) ((add_le_add_left ((w5_a a z).trans
    (add_le_add_right zM _)) 1).trans h1) ((add_le_add_left ((w5_a o9 _).trans
    (add_le_add_right ((w5_n k.1 z).trans_le zM) _)) 1).trans F) I ?_
   rw [add_assoc, ← w5_A, hzv, add_assoc v, E, add_zero, add_assoc a, add_assoc v, E, add_zero]
   exact iv.1
 have : k = 0 := not_not.mp fun J =>
  let d := o9 - a; let N := hexNorm d
  have dn : N ≤ hexNorm a + hexNorm o9 := Nat.add_comm _ _ ▸ w5_b o9 a
  let T (z) := d + w5_k k.1 z
  have H {z} (c : hexNorm z ≤ M) : b (a + T z) = b (a + z) :=
   (show a + T z = o9 + w5_k k.1 z by change a + (o9 - a + _) = _; rw [← add_assoc, add_comm a,
    sub_add_cancel]) ▸ (K _ c z rfl).1
  let ⟨j5, x, t⟩ := w5_4a k J d
  have s : hexNorm j5 + 1 ≤ M := (Nat.succ_le_succ (x.trans dn)).trans hM
  have B : hexNorm (a + j5) + 1 ≤ R :=
   (Nat.succ_le_succ ((w5_a a j5).trans (add_le_add_right (le_of_lt s) _))).trans h1
  by
  by_cases h0 : hexNorm (T j5 - j5) = 0
  · have S : d + w5_k k.1 j5 = j5 := sub_eq_zero.mp (w5_0.mp h0)
    have h1 := H (z := j5 + w5_d 0) ((w5_a j5 (1, 0)).trans s)
    rw [show a + T (j5 + w5_d 0) = a + j5 + w5_d k by
     change a + (d + w5_k k.1 (j5 + w5_d 0)) = _; rw [w5_A, w5_q, ← add_assoc d, S, ← add_assoc]
     exact congrArg (a + j5 + w5_d ·) (Fin.ext (show (0 + k.1) % 6 = k.1 by
      rw [zero_add]; exact Nat.mod_eq_of_lt k.2)), ← add_assoc] at h1
    obtain ⟨A, hs⟩ := l (a + j5) B; rw [hs k, hs 0] at h1
    exact J ((w5_6 n (h6 _ (le_of_lt B)) ⟨_, A⟩).2.2.1 (Subtype.ext h1))
  · have ad := w5_w (l (a + j5) B) (v := a + T j5)
     (by change hexNorm (a + T j5 - (a + j5)) = 1; rw [add_sub_add_left_eq_sub]
         exact le_antisymm t (Nat.pos_of_ne_zero h0))
    rw [H (le_of_lt s)] at ad; exact G.loopless.irrefl _ ad
 (this ▸ K _ hw w rfl).1
private lemma w5_3a {m Q : ℕ} {t : ℝ} (hm : 1 ≤ m) (j : 0 < t) (u : Q = 10 ^ 39)
  (P : ℕ → ℕ → ℝ × ℝ) (g : ∀ s ≤ 5 * Q * m, P m s = P 0 s)
  (hq : ∀ i < m, ∀ s < 5 * Q * m, let c (a b : ℝ × ℝ) := a.1 * b.2 - a.2 * b.1
   (2 / 10 ^ 33 : ℝ) * t ^ 2 ≤ c (P i s) (P (i + 1) s) - c (P i (s + 1)) (P (i + 1) (s + 1)) +
    (c (P (i + 1) s) (P (i + 1) (s + 1)) - c (P i s) (P i (s + 1))))
  (sl : ∀ i < m, ∀ s ≤ 5 * Q * m, |(P (i + 1) s).1 - (P i s).1| ≤ 1500 * t ∧
   |(P (i + 1) s).2 - (P i s).2| ≤ 1500 * t) : False :=
 let H := 5 * Q * m; let d (a b : ℝ × ℝ) := a.1 * b.2 - a.2 * b.1
 let A (s) := ∑ i ∈ range m, d (P i s) (P (i + 1) s)
 have v (s) (hs : s < H) : (m : ℝ) * (2 / 10 ^ 33 * t ^ 2) ≤ A s - A (s + 1) := by
  have h := sum_le_sum fun i f => hq i (mem_range.mp f) s hs
  rwa [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_sub_distrib,
   sum_range_sub fun i => d (P i s) (P i (s + 1)), g s hs.le, g (s + 1) hs, sub_self, add_zero] at h
 have lo : (H : ℝ) * (m * (2 / 10 ^ 33 * t ^ 2)) ≤ A 0 - A H := by
  have h := sum_le_sum fun s hs => v s (mem_range.mp hs)
  rwa [sum_const, card_range, nsmul_eq_mul, sum_range_sub' A] at h
 have l (s) (hs : s ≤ H) : |A s| ≤ 4500000 * (m : ℝ) ^ 2 * t ^ 2 := by
  have w (i) (f : i ≤ m) : |(P i s).1 - (P 0 s).1| ≤ i * (1500 * t) ∧
    |(P i s).2 - (P 0 s).2| ≤ i * (1500 * t) := by
   induction i with
   | zero => rw [sub_self, sub_self, abs_zero, Nat.cast_zero, zero_mul]; exact ⟨le_rfl, le_rfl⟩
   | succ i ih =>
    obtain ⟨a, c⟩ := ih (le_of_lt f); obtain ⟨b, e⟩ := sl i f s hs
    rw [Nat.cast_succ, add_one_mul]
    exact ⟨(abs_sub_le _ (P i s).1 _).trans (add_comm (i * (1500 * t)) _ ▸ add_le_add b a),
     (abs_sub_le _ (P i s).2 _).trans (add_comm (i * (1500 * t)) _ ▸ add_le_add e c)⟩
  rw [show A s = ∑ i ∈ range m, w5_t (P 0 s) (P i s) (P (i + 1) s) by
   rw [sum_congr rfl fun i _ => (by dsimp only [w5_t, d]; ring1 :
    w5_t (P 0 s) (P i s) (P (i + 1) s) = d (P i s) (P (i + 1) s) +
     (d (P 0 s) (P i s) - d (P 0 s) (P (i + 1) s))), sum_add_distrib,
    sum_range_sub' fun i => d (P 0 s) (P i s), g s hs, sub_self, add_zero]]
  refine (abs_sum_le_sum_abs ..).trans
   ((sum_le_sum fun i f => (?_ : _ ≤ 4500000 * (m : ℝ) * t ^ 2)).trans_eq
    (by rw [sum_const, card_range, nsmul_eq_mul]; ring1))
  have im := mem_range.mp f; obtain ⟨r, p⟩ := w i im.le; obtain ⟨o, n⟩ := sl i im s hs
  have p0 := mul_nonneg (by norm_num1 : (0 : ℝ) ≤ 1500) j.le
  have hm' := w5_V2 (Nat.cast_le (α := ℝ).mpr im.le) p0
  have mp := mul_nonneg (Nat.cast_nonneg m) p0
  rw [show w5_t (P 0 s) (P i s) (P (i + 1) s) = ((P i s).1 - (P 0 s).1) *
   ((P (i + 1) s).2 - (P i s).2) - ((P i s).2 - (P 0 s).2) * ((P (i + 1) s).1 - (P i s).1) by
    unfold w5_t; ring1]; refine (abs_sub ..).trans ?_; rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul (r.trans hm') n (abs_nonneg _) mp)
   (mul_le_mul (p.trans hm') o (abs_nonneg _) mp)).trans_eq (by ring1)
 have k : A 0 - A H ≤ 9000000 * (m : ℝ) ^ 2 * t ^ 2 := (le_abs_self _).trans
  ((abs_sub ..).trans ((add_le_add (l 0 (Nat.zero_le _)) (l H le_rfl)).trans_eq (by ring1)))
 have mp' := mul_pos (sq_pos_of_pos (Nat.cast_pos (α := ℝ).mpr hm)) (sq_pos_of_pos j)
 by
 rw [show (H : ℝ) * (m * (2 / 10 ^ 33 * t ^ 2)) = 10000000 * m ^ 2 * t ^ 2 by
  rw [Nat.cast_mul, Nat.cast_mul, u, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
   show (10 : ℝ) ^ 39 = 10 ^ 6 * 10 ^ 33 from pow_add 10 6 33]
  have q0 := (w5_x 33).ne'; generalize ((10 : ℝ) ^ 33) = q at q0 ⊢
  rw [show 5 * (10 ^ 6 * q) * (m : ℝ) * (m * (2 / q * t ^ 2)) =
   10000000 * m ^ 2 * t ^ 2 * (q / q) by ring1, div_self q0, mul_one]] at lo
 rw [mul_assoc] at lo k
 exact not_lt_of_ge (lo.trans k) (mul_lt_mul_of_pos_right (by norm_num1) mp')
private lemma w5_I {S} (F : ∀ x ∈ S, ‖x‖ = 1)
  (mp : ∀ p ∈ facetsOf S, (S.filter fun v => inner ℝ v p.1 = p.2).card = 3)
  {t} (J : 0 < t) (t2 : 31250 * t ^ 2 ≤ 1 / 2)
  (fh : ∀ p ∈ facetsOf S, 1 - 31250 * t ^ 2 ≤ p.2)
  (eg0 : ∀ u v : S, (oneSkeleton S).Adj u v → ‖u.1 - v.1‖ ≤ 500 * t)
  (sp0 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 10 ^ 10 : ℝ) * t ≤ ‖x - y‖)
  {nx : ∀ u v, (oneSkeleton S).Adj u v → S} (A : w5_8 nx)
  (f1 : ∀ u v (h : (oneSkeleton S).Adj u v), ∃ p, IsPosFacet S u.1 v.1 (nx u v h).1 p)
  {D : ℤ × ℤ → S} {R R' : ℕ} (R2 : 1 ≤ R') (RR : 10 ^ 41 * R' ≤ R)
  (Rt : (R : ℝ) * (500 * t) ≤ 1 / 10)
  (h6 : ∀ u, hexNorm u ≤ R → vertexDegree (oneSkeleton S) (D u) = 6)
  (Z : ∀ u, hexNorm u + 1 ≤ R → w5_S A D u) : Set.InjOn D (hexBall R') :=
 fun G V T U Y => not_not.mp fun N0 =>
 have A1 := w5_u.mp V; have A2 := w5_u.mp U; let i9 := T - G
 let ⟨E, g0⟩ := w5_K i9; have hr0 := g0.1; have hr1 := g0.2; let j3 := 6 - E.1
 have rk (u : ℤ × ℤ) : w5_k j3 (w5_k E.1 u) = u :=
  (w5_C _ _ u).trans ((congrArg (w5_k · u) (Nat.sub_add_cancel E.2.le)).trans (w5_F u))
 let d := w5_k E.1 i9; let m := hexNorm d
 have M1 : 1 ≤ m := Nat.pos_of_ne_zero fun B =>
  N0 (sub_eq_zero.mp (w5_0.mp ((w5_n E.1 i9).symm.trans B))).symm
 have M2 : m ≤ 2 * R' := (w5_n E.1 i9).trans_le
  ((w5_b T G).trans (by rw [two_mul]; exact add_le_add A2 A1))
 have da : d.1 = m := by dsimp only [m]; rw [w5_E hr0 hr1, Int.natAbs_of_nonneg (hr0.trans hr1)]
 let j (u) := D (w5_k j3 u)
 have W {u} (I : hexNorm u + 1 ≤ R) : w5_S A j u := by
  obtain ⟨B, hs⟩ := Z (w5_k j3 u) ((w5_n j3 u).symm ▸ I)
  have m6 := (w5_6 A (h6 _ ((w5_n j3 u).trans_le (le_of_lt I))) ⟨_, B⟩).2.1
  have K : j (u + (1, 0)) = ((w5_c A.2.1 (j u))^[j3 % 6] ⟨_, B⟩).1 := by
   change D (w5_k j3 (u + w5_d 0)) = _; rw [w5_A, w5_q, hs]
   exact congrArg (fun n => ((w5_c A.2.1 (j u))^[n] ⟨_, B⟩).1)
    (congrArg (· % 6) (zero_add j3))
  refine ⟨K ▸ ((w5_c A.2.1 (j u))^[j3 % 6] ⟨_, B⟩).2, fun k => ?_⟩
  dsimp only [j]; rw [w5_A, w5_q, hs,
   show (⟨j (u + (1, 0)), _⟩ : {z : S // (oneSkeleton S).Adj (j u) z}) = _ from Subtype.ext K,
   ← iterate_add_apply]
  exact congrArg (·.1) ((congrArg (fun n => (w5_c A.2.1 (D (w5_k j3 u)))^[n] ⟨_, B⟩)
   (Nat.add_mod_mod k.1 j3 6).symm).trans (m6 (k.1 + j3 % 6)))
 let Q := 10 ^ 39; have Qp := Nat.one_le_pow 39 10 (w5_z rfl)
 have QR : 100 * (Q * R') ≤ R := by
  rwa [← mul_assoc, show 100 * Q = 10 ^ 41 from (pow_add 10 2 39).symm]
 have C : 1 ≤ Q * R' ∧ R' ≤ Q * R' := ⟨Nat.mul_pos Qp R2, Nat.le_mul_of_pos_left R' Qp⟩
 have gp {w} (hw : hexNorm w ≤ 20 * (Q * R')) : j (w + d) = j w := by
  dsimp only [j]; rw [w5_A, rk]; have P {a b} (h : a ≤ b) := Nat.mul_le_mul_right (Q * R') h
  have g1 {x} (hx : x ≤ R') : x + 30 * (Q * R') + 1 ≤ R :=
   ((add_le_add (add_le_add (hx.trans C.2) le_rfl) C.1).trans
    (by rw [add_comm (Q * R'), ← add_one_mul, ← add_one_mul]
        exact P (w5_z rfl))).trans QR
  have hh := w5_O A h6 Z (M := 30 * (Q * R'))
   ((add_le_add (add_le_add (A1.trans C.2) (A2.trans C.2)) C.1).trans
    (by rw [← two_mul, ← add_one_mul]; exact P (w5_z rfl)))
   (g1 A1) (g1 A2) Y (w := w5_k j3 w - G) ((w5_b _ G).trans (by
    rw [w5_n]; exact (add_le_add hw (A1.trans C.2)).trans
     (by rw [← add_one_mul]; exact P (w5_z rfl))))
  have cm (a b c : ℤ) : a + (b - c) = b + (a - c) := by
   rw [← add_sub_assoc, add_comm a, add_sub_assoc]
  rwa [show T + (w5_k j3 w - G) = w5_k j3 w + i9 from Prod.ext (cm ..) (cm ..),
   add_sub_cancel] at hh
 let o0 := (j 0).1; have P1 := F o0 (j 0).2
 let o3 := (exists_unit_perp o0 P1).1; let o4 := crossVec o0 o3
 have ho := (exists_unit_perp o0 P1).2
 let g (u) := w5_N o3 o4 o0 (j u).1
 have z0 : ‖o0 - o0‖ ≤ 1 / 10 := by rw [sub_self, norm_zero]; exact pow_one (10 : ℝ) ▸ (w5_i 1).le
 have N {u} (I : hexNorm u + 1 ≤ R) : ‖(j u).1 - o0‖ ≤ 1 / 10 := by
  have G0 (k) (hk : k + 1 ≤ R) : ∀ v, hexNorm v = k → w5_g (oneSkeleton S) (j 0) k (j v) := by
   induction k with
   | zero => intro v hv; exact congrArg j (w5_0.mp hv)
   | succ k ih =>
    intro v hv; obtain ⟨w, wu, wn⟩ := w5_v (by rw [hv]; exact Nat.succ_pos k)
    have hw := Nat.succ.inj (wn.trans hv)
    exact Or.inr ⟨_, ih (le_of_lt hk) w hw, w5_w (W (hw.symm ▸ le_of_lt hk)) wu⟩
  exact (w5_L (mul_nonneg (w5_7a 499).le J.le) eg0 (G0 _ I u rfl)).trans
   ((w5_V2 (Nat.cast_le.mpr (le_of_lt I)) (mul_nonneg (w5_7a 499).le J.le)).trans Rt)
 have L {u v w} (nu : hexNorm u + 1 ≤ R) (nv : hexNorm v + 1 ≤ R) (nw : hexNorm w + 1 ≤ R)
   (tr : IsHexPosTriangle u v w) : (1 / 10 ^ 33 : ℝ) * t ^ 2 ≤ w5_t (g u) (g v) (g w) := by
  obtain ⟨ha, he⟩ := w5_T (W nu) tr; obtain ⟨pf, f2⟩ := f1 _ _ ha
  have f3 : IsPosFacet S (j u).1 (j v).1 (j w).1 pf := by rw [← he]; exact f2
  have tp := w5_V F mp J t2 sp0 f3 (fh pf f2.1)
  have X {q} (nq : hexNorm q + 1 ≤ R) : 0 < inner ℝ (j q).1 o0 ∧ inner ℝ (j q).1 o0 ≤ 1 ∧
    (j q).1 = inner ℝ (j q).1 o0 • ((g q).1 • o3 + (g q).2 • o4 + o0) := by
   have b := w5_G ho (F _ (j q).2) P1 (N nq) z0
   have p := (div_pos (w5_7a 198) (w5_7a 199)).trans_le b.1
   refine ⟨p, b.2.1, ?_⟩; conv_lhs => rw [onb_expand ho (j q).1]
   dsimp only [g, w5_N]; rw [smul_add, smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ _ p.ne', mul_div_cancel₀ _ p.ne']
  obtain ⟨dx, ux, ex⟩ := X nu; obtain ⟨dy, uy, ey⟩ := X nv; obtain ⟨dz, uz, ez⟩ := X nw
  have sc (a b c : ℝ) (x y z) :
    tripleProduct (a • x) (b • y) (c • z) = a * b * c * tripleProduct x y z := by
   have O (r : ℝ) (p q k) : tripleProduct (r • p) q k = r * tripleProduct p q k := by
    have h := w5_M p p q k r 0; rwa [zero_smul, add_zero, zero_mul, add_zero] at h
   rw [O, ← (tripleProduct_cyclic x _ _).1, O, ← (tripleProduct_cyclic y _ _).1, O,
    ← (tripleProduct_cyclic z _ _).1]; ring1
  conv_rhs at tp => rw [ex, ey, ez, sc, w5_Q ho (g u) (g v) (g w)]
  exact tp.trans (mul_le_of_le_one_left (pos_of_mul_pos_right
   ((mul_pos (w5_i 33) (sq_pos_of_pos J)).trans_le tp) (mul_pos (mul_pos dx dy) dz).le).le
   (mul_le_one₀ (mul_le_one₀ ux dy.le uy) dz.le uz))
 let H := 5 * Q * m
 have HR : m + H ≤ 20 * (Q * R') := by
  have b2 : Q * m ≤ 2 * (Q * R') := by rw [mul_left_comm]; exact Nat.mul_le_mul_left Q M2
  exact ((by dsimp only [H]; rw [mul_assoc, add_comm] : m + H = 5 * (Q * m) + m).trans_le
   ((add_le_add_right (Nat.le_mul_of_pos_left m Qp) _).trans_eq
    (add_one_mul 5 (Q * m)).symm)).trans
   ((Nat.mul_le_mul_left 6 b2).trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (w5_z rfl)))
 let l (i s : ℕ) : ℤ × ℤ := (i, min (i : ℤ) d.2 + s)
 have s0 {i s : ℕ} (o : i ≤ m) (hs : s ≤ H) : hexNorm (l i s) ≤ m + H :=
  have u0 := le_min (Int.natCast_nonneg i) hr0; have ui := min_le_left (i : ℤ) d.2
  have nb {z : ℤ} {k : ℕ} (a : 0 ≤ z) (b : z ≤ k) : z.natAbs ≤ k :=
   Int.ofNat_le.mp ((Int.natAbs_of_nonneg a).symm ▸ b)
  w5_l ((Int.natAbs_natCast i).trans_le (o.trans (Nat.le_add_right m H)))
   (nb (add_nonneg u0 (Int.natCast_nonneg s)) ((Nat.cast_add (R := ℤ) m H).symm ▸
    add_le_add (ui.trans (Int.ofNat_le.mpr o)) (Int.ofNat_le.mpr hs)))
   ((sub_add_eq_sub_sub (i : ℤ) (min (i : ℤ) d.2) s).symm ▸ (Int.natAbs_sub_le _ _).trans
    (add_le_add (nb (sub_nonneg.mpr ui) ((sub_le_self _ u0).trans (Int.ofNat_le.mpr o)))
     ((Int.natAbs_natCast s).trans_le hs)))
 have sn {i s} (o : i ≤ m) (hs : s ≤ H) : hexNorm (l i s) + 1 ≤ R := ((add_le_add ((s0 o
  hs).trans HR) C.1).trans (add_one_mul 20 _ ▸ Nat.mul_le_mul_right _ (w5_z rfl))).trans QR
 have pr (s) (hs : s ≤ H) : g (l m s) = g (l 0 s) :=
  congrArg (fun v : S => w5_N o3 o4 o0 v.1)
   ((show l m s = l 0 s + d from Prod.ext (by change (m : ℤ) = 0 + d.1; rw [zero_add, da])
    (by change min (m : ℤ) d.2 + s = min ((0 : ℕ) : ℤ) d.2 + s + d.2
        rw [min_eq_right (da ▸ hr1), Nat.cast_zero, min_eq_left hr0]; ring1)) ▸
    gp ((s0 (Nat.zero_le _) hs).trans HR))
 have se (i s : ℕ) : let x : ℤ := i; let y := min x d.2 + s
   l i (s + 1) = (x, y + 1) ∧ (l (i + 1) s = (x + 1, y + 1) ∧
    l (i + 1) (s + 1) = (x + 1, y + 1 + 1) ∨
    l (i + 1) s = (x + 1, y) ∧ l (i + 1) (s + 1) = (x + 1, y + 1)) := by
  have f (a b : ℕ) {x c : ℤ} (g : (a : ℤ) = x) (h : min (a : ℤ) d.2 + b = c) : l a b = (x, c) :=
   Prod.ext g h
  refine ⟨f i _ rfl (by rw [Nat.cast_succ, add_assoc]), if h : (i : ℤ) < d.2 then ?_ else ?_⟩
  · have e : min ((i + 1 : ℕ) : ℤ) d.2 = min (i : ℤ) d.2 + 1 := by
     rw [Nat.cast_succ, min_eq_left (Int.add_one_le_iff.mpr h), min_eq_left h.le]
    exact Or.inl ⟨f _ s (Nat.cast_succ i) (by rw [e]; ring1),
     f _ _ (Nat.cast_succ i) (by rw [e, Nat.cast_succ]; ring1)⟩
  · have hg := le_of_not_gt h; have e : min ((i + 1 : ℕ) : ℤ) d.2 = min (i : ℤ) d.2 := by
     rw [Nat.cast_succ, min_eq_right (hg.trans (Int.le_add_one le_rfl)), min_eq_right hg]
    exact Or.inr ⟨f _ s (Nat.cast_succ i) (by rw [e]),
     f _ _ (Nat.cast_succ i) (by rw [e, Nat.cast_succ, add_assoc])⟩
 w5_3a M1 J rfl (fun i s => g (l i s)) pr (fun i o s hs => by
  intro c; have q {a b} (h : (1 / 10 ^ 33 : ℝ) * t ^ 2 ≤ a) (k : (1 / 10 ^ 33 : ℝ) * t ^ 2 ≤ b) :=
   (by ring1 : (2 / 10 ^ 33 : ℝ) * t ^ 2 = _ + _).trans_le (add_le_add h k)
  have n0 := sn o.le hs.le; have n1 := sn o hs.le; have n2 := sn o.le hs; have n3 := sn o hs
  rcases se i s with ⟨e2, ⟨e1, e3⟩ | ⟨e1, e3⟩⟩
  · exact (q (L n0 n1 n2 (by rw [e1, e2]; exact Or.inr ⟨rfl, rfl⟩))
     (L n2 n1 n3 (by rw [e2, e1, e3]; exact Or.inl ⟨rfl, rfl⟩))).trans_eq
     (by dsimp only [w5_t, c]; ring1)
  · exact (q (L n0 n1 n3 (by rw [e1, e3]; exact Or.inl ⟨rfl, rfl⟩))
     (L n0 n3 n2 (by rw [e3, e2]; exact Or.inr ⟨rfl, rfl⟩))).trans_eq
     (by dsimp only [w5_t, c]; ring1))
  fun i o s hs => by
   have ad : HexAdj (l i s) (l (i + 1) s) := (se i s).2.elim
    (fun ⟨e, _⟩ => by change hexNorm (_ - _) = 1; rw [e, Prod.mk_sub_mk, add_sub_cancel_left,
     add_sub_cancel_left]; rfl) fun ⟨e, _⟩ => by
     change hexNorm (_ - _) = 1; rw [e, Prod.mk_sub_mk, add_sub_cancel_left, sub_self]; rfl
   have d3 : 3 * ‖(j (l (i + 1) s)).1 - (j (l i s)).1‖ ≤ 1500 * t :=
    (w5_V1 (norm_sub_rev (j (l i s)).1 _ ▸ eg0 _ _ (w5_w (W (sn o.le hs))
     ad)) (w5_7a 2).le).trans_eq (by ring1)
   obtain ⟨-, -, l1, l2⟩ := w5_G ho (F _ (j _).2) (F _ (j _).2) (N (sn o hs)) (N (sn o.le hs))
   exact ⟨l1.trans d3, l2.trans d3⟩
private lemma w5_J {a c : ℝ} {n : ℕ} (d : 0 ≤ a) (b : 0 < c) (hn : ⌈(a / c) ^ 6⌉₊ ≤ n) :
  a ≤ c * (n : ℝ) ^ ((1 : ℝ) / 6) := (mul_div_cancel₀ a b.ne').symm.trans_le <| w5_V1
 ((by rw [← rpow_natCast, ← rpow_mul (div_nonneg d b.le)]; norm_num1; exact (rpow_one _).symm :
  a / c = ((a / c) ^ 6) ^ ((1 : ℝ) / 6)).trans_le (rpow_le_rpow (pow_nonneg (div_nonneg d b.le) 6)
   ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) (by norm_num1))) b.le
private lemma w5_Z {V} [Fintype V] (P : V → Prop) [DecidablePred P] :
  Set.ncard {u : V | P u} = (univ.filter P).card :=
 (congrArg Set.ncard (Set.ext fun _ => ⟨fun h => mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h⟩),
   fun h => (mem_filter.mp (mem_coe.mp h)).2⟩)).trans (Set.ncard_coe_finset _)
private lemma w5_X {n : ℕ} (n4 : 4 ≤ n) {S} (a : IsInscribedPointSet n S)
  (B0 : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) ⊆ convexHull ℝ (S : Set _))
  (mp : ∀ p ∈ facetsOf S, (S.filter fun v => inner ℝ v p.1 = p.2).card = 3) :
  ∃ (d : ∀ u v, (oneSkeleton S).Adj u v → S), w5_8 d ∧
   ∀ u v (h : (oneSkeleton S).Adj u v), ∃ p, IsPosFacet S u.1 v.1 (d u v h).1 p :=
 have pt := simplicial_planarTriangulation n4 a.1 a.2 one_half_pos B0 mp
 have bj := simplicial_edge_iff_posFacet one_half_pos B0 a.2 mp; let G := oneSkeleton S
 have ec {u v : S} (h : G.Adj u v) := (bj.2.1 u.1 u.2 v.1 v.2).mp h
 have mk {u v z : S} {p} (h : IsPosFacet S u.1 v.1 z.1 p) : G.Adj u v :=
  (bj.2.1 _ u.2 _ v.2).mpr ⟨z.1, p, h⟩
 let f (u v : S) (h : G.Adj u v) : S := ⟨(ec h).choose, (ec h).choose_spec.choose_spec.2.2.2.1⟩
 have g {u v} (h : G.Adj u v) := (ec h).choose_spec.choose_spec
 ⟨f, ⟨fun _ _ h => mk (isPosFacet_basic mp (g h)).2.2.2.1,
  fun _ _ h => (mk (isPosFacet_basic mp (g h)).2.2.2.2.1).symm,
  fun _ _ h h' => Subtype.ext (bj.1 (g h') (isPosFacet_basic mp (g h)).2.2.2.1).2,
  fun _ _ h h' => Subtype.ext (bj.1 (g h') (isPosFacet_basic mp (g h)).2.2.2.2.1).2,
  fun u i3 i h1 j => by
   have h12 := pt.2.2 u i3 i h1 j; induction h12 with
   | refl => exact .refl
   | @tail b c _ bc e =>
    obtain ⟨p, hp⟩ := bc; have hub := mk (z := c) hp
    exact .tail (e hub) ⟨hub, Subtype.ext (bj.1 (g hub) hp).2⟩⟩, fun _ _ h => ⟨_, g h⟩⟩
private lemma w5_4 {V} [Fintype V] (G : SimpleGraph V) {R R' B K} (g : R' ≤ R)
  (hK : nonHexDefectCount G ≤ K)
  (bc : ∀ v : V, ∀ A : Finset V, (∀ z ∈ A, w5_g G v (14 * R) z) → A.card ≤ B)
  (y : 2 * K * B < Fintype.card V) :
  ∃ C : Finset V, C.card = K ∧ (∀ v ∈ C, ∀ z, w5_g G v (7 * R) z → vertexDegree G z = 6) ∧
   (∀ i3 ∈ C, ∀ i4 ∈ C, i3 ≠ i4 → ∀ z, w5_g G i3 R' z → ¬w5_g G i4 R' z) := by classical exact (
 let df := univ.filter fun u : V => vertexDegree G u ≠ 6
 have dc := (w5_Z _).symm.trans_le hK
 have q (m) (hm : m ≤ K) : ∃ C : Finset V, C.card = m ∧
   (∀ v ∈ C, ∀ z, w5_g G v (7 * R) z → vertexDegree G z = 6) ∧
   (∀ i3 ∈ C, ∀ i4 ∈ C, i3 ≠ i4 → ∀ z, w5_g G i3 R' z → ¬w5_g G i4 R' z) := by
  induction m with
  | zero => exact ⟨∅, rfl, fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
  | succ m ih =>
   obtain ⟨C, i, x, r⟩ := ih (le_of_lt hm)
   obtain ⟨v, -, l⟩ := exists_mem_notMem_of_card_lt_card
    (s := (df ∪ C).biUnion fun w => univ.filter (w5_g G w (14 * R))) (t := univ) <|
    card_univ (α := V).symm ▸ lt_of_le_of_lt (card_biUnion_le.trans
     ((sum_le_sum fun w _ => bc w _ fun _ h => (mem_filter.mp h).2).trans (by
      rw [sum_const, smul_eq_mul, two_mul]
      exact Nat.mul_le_mul_right B ((card_union_le ..).trans
       (add_le_add dc (i.trans_le (le_of_lt hm))))))) y
   have d {w} (hw : w ∈ df ∪ C) (c : w5_g G w (14 * R) v) :=
    l (mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨mem_univ _, c⟩⟩)
   refine ⟨insert v C, by rw [card_insert_of_notMem fun h =>
    d (mem_union_right _ h) (w5_o v _), i], fun u o z c => ?_, fun n h1 o9 h2 ne => ?_⟩
   · exact (mem_insert.mp o).elim (fun e => not_not.mp fun p =>
      d (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, p⟩))
       (w5_m (Nat.mul_le_mul_right R (w5_z rfl)) (w5_Y (e ▸ c)))) fun h => x u h z c
   · have f {w} (hw : w ∈ C) (z) (k : w5_g G v R' z) (j : w5_g G w R' z) :=
      d (mem_union_right _ hw) (w5_m ((add_le_add g g).trans
       (by rw [← two_mul]; exact Nat.mul_le_mul_right R (w5_z rfl))) (w5_B j (w5_Y k)))
     rcases mem_insert.mp h1 with e1 | h1 <;> rcases mem_insert.mp h2 with e2 | h2
     exacts [(ne (e1.trans e2.symm)).elim, e1 ▸ f h2,
      fun z a b => f h1 z (e2 ▸ b) a, r n h1 o9 h2 ne]
 q K le_rfl)
private lemma w5_5 {n K : ℕ} (n4 : 4 ≤ n) (nb : (10 : ℝ) ^ 420 ≤ n) (Kl : K ^ 6 ≤ n) :
  let K' := max 1 K; let t := (sqrt n)⁻¹; let o5 := hexEdgeScale n
  ∃ R R' : ℕ, 10 ≤ R' ∧ 10 ^ 41 * R' ≤ R ∧ (R : ℝ) * t ≤ 1 / 10 ^ 18 ∧
   2 * K' * (10 ^ 32 * R ^ 2) < n ∧ 0 < o5 ∧ 3 * t ≤ o5 ∧ 31250 * t ^ 2 ≤ 1 / 2 ∧
   (200 : ℝ) ≤ (R' : ℝ) ^ 2 * o5 / 10 ^ 6 ∧ (200 : ℝ) * R' * o5 ≤ 1 / 400 ∧
   (1 / 10 ^ 379 : ℝ) * (n / (K' : ℝ) ^ 3) ≤ 1 / 10 ^ 13 * (R' : ℝ) ^ 6 * o5 ^ 4 :=
 let K' := max 1 K; let t : ℝ := (sqrt n)⁻¹; let o5 := hexEdgeScale n
 have c : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (w5_z rfl) n4)
 have sn := sqrt_pos.mpr c; have tp := inv_pos.mpr sn; have l : (0 : ℝ) < 3 := by norm_num1
 have i : t ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow, sq_sqrt c.le]
 have x : (1 : ℝ) ≤ K' := Nat.one_le_cast.mpr (le_max_left 1 K); have Kp := one_pos.trans_le x
 have w : (K' : ℝ) ^ 6 ≤ n := (Nat.cast_pow K' 6).symm.trans_le <| Nat.cast_le.mpr <| by
  change max 1 K ^ 6 ≤ n; rcases le_total 1 K with h | h
  · rwa [max_eq_right h]
  · rw [max_eq_left h]; exact le_trans (w5_z rfl) n4
 have p6 {a b : ℝ} (E : 0 ≤ b) (h : a ^ 6 ≤ b ^ 6) : a ≤ b :=
  le_of_not_gt fun g => not_lt_of_ge h (pow_lt_pow_left₀ g E (Nat.succ_ne_zero 5))
 have B : (10 : ℝ) ^ 140 ≤ sqrt n / K' := (le_div_iff₀ Kp).mpr <| p6 sn.le <| by
  rw [mul_pow, ← pow_mul, show (140 : ℕ) * 6 = 420 * 2 from rfl, pow_mul,
   show sqrt n ^ 6 = (sqrt n ^ 2) ^ 3 from pow_mul _ 2 3, sq_sqrt c.le, pow_succ (n : ℝ) 2]
  exact mul_le_mul (pow_le_pow_left₀ (w5_x 420).le nb 2) w (pow_nonneg Kp.le 6) (sq_nonneg _)
 let ⟨sq, f, v, A⟩ : ∃ sq : ℝ, sq ^ 2 = n / K' ∧ 0 ≤ sq ∧ 10 ^ 175 ≤ sq :=
  ⟨sqrt (n / K'), sq_sqrt (div_nonneg c.le Kp.le), sqrt_nonneg _,
   le_sqrt_of_sq_le <| (le_div_iff₀ Kp).mpr <| p6 c.le <| by
    rw [mul_pow, ← pow_mul, ← pow_mul, show 175 * 2 * 6 = 420 * 5 from rfl, pow_mul,
     pow_succ (n : ℝ) 5]
    exact mul_le_mul (pow_le_pow_left₀ (w5_x 420).le nb 5) w
     (pow_nonneg Kp.le 6) (pow_nonneg c.le 5)⟩
 have q (k) (D : k + 2 ≤ 175) :
   ∃ m : ℕ, 10 ≤ m ∧ (m : ℝ) ≤ sq / 10 ^ k ∧ sq / 10 ^ (k + 1) ≤ m := by
  have p : (100 : ℝ) ≤ sq / 10 ^ k := (le_div_iff₀ (w5_x k)).mpr <|
   (show (100 : ℝ) * 10 ^ k = 10 ^ (k + 2) by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num1, mul_comm, ← pow_add]).trans_le ((w5_y D).trans A)
  have o : sq / 10 ^ (k + 1) ≤ ⌊sq / 10 ^ k⌋₊ := by
   rw [pow_succ, div_mul_eq_div_div]; linarith only [p, Nat.lt_floor_add_one (sq / 10 ^ k)]
  exact ⟨_, Nat.cast_le (α := ℝ).mp ((by rw [pow_succ, div_mul_eq_div_div]; linarith only [p] :
   (10 : ℝ) ≤ _).trans o), Nat.floor_le (div_nonneg v (w5_x k).le), o⟩
 let ⟨R, _, s, F⟩ := q 18 (w5_z rfl); let ⟨R', G, j, d⟩ := q 60 (w5_z rfl)
 have R0 := div_nonneg v (w5_x 61).le
 have u : 10 ^ 41 * R' ≤ R := Nat.cast_le (α := ℝ).mp <| by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact ((w5_V1 j (w5_x 41).le).trans_eq ((eq_div_iff (w5_x 19).ne').mpr (by
   rw [show (10 : ℝ) ^ 41 * (sq / 10 ^ 60) * 10 ^ 19 = sq * (10 ^ 41 * 10 ^ 19) / 10 ^ 60 by ring1,
    ← pow_add, mul_div_cancel_right₀ _ (w5_x 60).ne']))).trans F
 have r : (R : ℝ) * t ≤ 1 / 10 ^ 18 := (w5_V2 (s.trans
  (div_le_div_of_nonneg_right (le_sqrt_of_sq_le (f.trans_le (div_le_self c.le x)))
   (w5_x 18).le)) tp.le).trans_eq (by rw [div_mul_eq_mul_div, mul_inv_cancel₀ sn.ne'])
 have C : 2 * K' * (10 ^ 32 * R ^ 2) < n := Nat.cast_lt (α := ℝ).mp <| by
  have r2 := (pow_le_pow_left₀ (Nat.cast_nonneg R) s 2).trans_eq (by rw [div_pow, f, ← pow_mul])
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
   Nat.cast_ofNat]
  exact (w5_V1 (w5_V1 r2 (w5_x 32).le) (mul_nonneg zero_le_two Kp.le)).trans_lt (by
    rw [show 2 * (K' : ℝ) * (10 ^ 32 * (n / K' / 10 ^ 36)) = n / 5000 * (K' / K') by ring1,
     div_self Kp.ne', mul_one]; exact div_lt_self c (Nat.one_lt_cast.mpr (w5_z rfl)))
 have dn := mul_pos (sqrt_pos.mpr l) c
 have e : 3 * t ≤ o5 ∧ o5 ≤ 4 * t := by
  refine ⟨le_sqrt_of_sq_le ?_, sqrt_le_iff.mpr ⟨mul_nonneg (w5_7a 3).le tp.le, ?_⟩⟩ <;>
   rw [mul_pow, i, ← div_eq_mul_inv]
  · rw [div_le_div_iff₀ c dn]; linarith only [w5_V2
     (sqrt_le_iff.mpr ⟨by norm_num1, by norm_num1⟩ : sqrt 3 ≤ 7 / 4) c.le,
     w5_V2 pi_bounds_d4.1.le c.le]
  · rw [div_le_div_iff₀ dn c]; linarith only [w5_V2
     (le_sqrt_of_sq_le (by norm_num1) : (8 / 5 : ℝ) ≤ sqrt 3) c.le, w5_V2 pi_bounds_d4.2.le c.le]
 have y : 31250 * t ^ 2 ≤ 1 / 2 := by
  rw [i, ← div_eq_mul_inv, div_le_iff₀ c, one_div_mul_eq_div, le_div_iff₀ two_pos]
  exact ((by norm_num1 : (31250 : ℝ) * 2 ≤ 10 ^ 6).trans (w5_y (w5_z rfl))).trans nb
 have ts : t ≤ o5 := (le_mul_of_one_le_left tp.le (Nat.one_le_cast.mpr (w5_z rfl))).trans e.1
 have I : (200 : ℝ) ≤ (R' : ℝ) ^ 2 * o5 / 10 ^ 6 := (le_div_iff₀ (w5_x 6)).mpr <| by
  refine le_trans ?_ (mul_le_mul ((by rw [div_pow, f, ← pow_mul] :
   (n : ℝ) / K' / 10 ^ 122 = (sq / 10 ^ 61) ^ 2).trans_le (pow_le_pow_left₀ R0 d 2))
   ts tp.le (sq_nonneg _))
  rw [mul_comm ((n : ℝ) / K' / 10 ^ 122) t, ← mul_div_assoc, ← mul_div_assoc,
   (inv_mul_eq_iff_eq_mul₀ sn.ne').mpr (mul_self_sqrt c.le).symm, le_div_iff₀ (w5_x 122)]
  exact (w5_V2 (by norm_num1 : (200 : ℝ) * 10 ^ 6 ≤ 10 ^ 9)
   (w5_x 122).le).trans (((pow_add (10 : ℝ) 9 122).symm.trans_le (w5_y (w5_z rfl))).trans B)
 have H : (200 : ℝ) * R' * o5 ≤ 1 / 400 :=
  ((w5_V1 e.2 (mul_nonneg (w5_7a 199).le (Nat.cast_nonneg R'))).trans_eq
   (by rw [mul_assoc, mul_left_comm (R' : ℝ), ← mul_assoc]; norm_num1; rfl :
    _ = (800 : ℝ) * (R' * t))).trans ((w5_V1
   ((w5_V2 (Nat.cast_le.mpr
    ((Nat.le_mul_of_pos_left R' (Nat.one_le_pow _ _ (w5_z rfl))).trans u)) tp.le).trans r)
   (by norm_num1)).trans (by norm_num1))
 have lo : (1 / 10 ^ 379 : ℝ) * (n / (K' : ℝ) ^ 3) ≤ 1 / 10 ^ 13 * (R' : ℝ) ^ 6 * o5 ^ 4 := by
  have r6 := (by rw [eq_comm, div_pow, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, f, ← pow_mul] :
   ((n : ℝ) / K') ^ 3 / 10 ^ 366 = (sq / 10 ^ 61) ^ 6).trans_le (pow_le_pow_left₀ R0 d 6)
  have s4 := (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, i, inv_pow, one_div] :
   1 / (n : ℝ) ^ 2 = t ^ 4).trans_le (pow_le_pow_left₀ tp.le ts 4)
  refine le_of_eq_of_le ?_ (mul_le_mul (w5_V1 r6 (w5_i 13).le) s4
   (one_div_nonneg.mpr (sq_nonneg _)) (mul_nonneg (w5_i 13).le (pow_nonneg (Nat.cast_nonneg _) 6)))
  rw [show (10 : ℝ) ^ 379 = 10 ^ 13 * 10 ^ 366 from pow_add 10 13 366, div_pow,
   one_div ((10 : ℝ) ^ 13 * _), mul_inv]; generalize ((10 : ℝ) ^ 366) = z
  rw [show (1 / 10 ^ 13 : ℝ) * (n ^ 3 / K' ^ 3 / z) * (1 / n ^ 2) =
   (10 ^ 13)⁻¹ * z⁻¹ * (n / K' ^ 3) * (n ^ 2 / n ^ 2) by ring1,
   div_self (pow_ne_zero 2 c.ne'), mul_one]
 ⟨R, R', G, u, r, C, (mul_pos l tp).trans_le e.1, e.1, y, I, H, lo⟩
private lemma w5_7 : ∃ ce D : ℝ, ∃ N₀, 0 < ce ∧ 0 < D ∧ 4 ≤ N₀ ∧ ∀ n, N₀ ≤ n → ∀ S,
  IsMaxVolumeInscribed n S → nonHexDefectCount (oneSkeleton S) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) →
   fejesTothConstant / n + ce / (n * ((max 1 (nonHexDefectCount (oneSkeleton S)) : ℕ) : ℝ) ^ 2) -
    D / n ^ 2 ≤ volumeDeficit S :=
 let ⟨j7, _, N1, de⟩ := maxVolumeInscribed_delone_and_bounded_degree
 let ⟨o, D, Y, M, co⟩ := maxVolumeInscribed_coercive_volumeDeficit_lower_bound
 ⟨o / 10 ^ 379, D, max j7 ⌈(10 : ℝ) ^ 420⌉₊, div_pos Y (w5_x 379), M,
  N1.trans (le_max_left ..), fun n H S d Kl =>
  have n4 := N1.trans ((le_max_left ..).trans H)
  have r : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (w5_z rfl) n4)
  let t : ℝ := (sqrt n)⁻¹; have tp := inv_pos.mpr (sqrt_pos.mpr r)
  let ⟨B0, _, fh, E0, S0, _⟩ := de n ((le_max_left ..).trans H) S d
  have l (u v : S) (h) : ‖u.1 - v.1‖ ≤ 500 * t := div_eq_mul_inv (500 : ℝ) _ ▸ E0 u v h
  have j (a s b I h) := div_eq_mul_inv (1 / 10 ^ 10 : ℝ) (sqrt n) ▸ S0 a s b I h
  have fh' (p) (hp : p ∈ facetsOf S) : 1 - 31250 * t ^ 2 ≤ p.2 := by
   rw [inv_pow, sq_sqrt r.le, ← div_eq_mul_inv]; exact fh p hp
  have mp := (maxVolumeInscribed_simplicial n4 d).2
  let ⟨nx, P, W⟩ := w5_X n4 d.1 B0 mp; let G := oneSkeleton S
  let K := nonHexDefectCount G; let K' := max 1 K; let o5 := hexEdgeScale n
  have K6 : K ^ 6 ≤ n := Nat.cast_le (α := ℝ).mp <| (Nat.cast_pow K 6).trans_le <|
   (pow_le_pow_left₀ (Nat.cast_nonneg K) Kl 6).trans_eq <| by
    rw [← rpow_natCast, ← rpow_mul r.le, show (1 : ℝ) / 6 * (6 : ℕ) = 1 by norm_num1, rpow_one]
  let ⟨R, R', R1, RR, Z, pk, P4, L2, O, MR, Ms, lo⟩ := w5_5 n4
   ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans H))) K6
  have rR := (Nat.le_mul_of_pos_left R' (Nat.one_le_pow _ _ (w5_z rfl))).trans RR
  have R9 := R1.trans rR
  by classical exact (
  let ⟨C, cc, X, cd⟩ := w5_4 G (B := 10 ^ 32 * R ^ 2) rR (le_max_right 1 K) (fun v A hA => by
   let L := ((14 * R : ℕ) : ℝ) * (500 * t)
   have k : L = 7000 * (R * t) := by
    dsimp only [L]; rw [Nat.cast_mul, Nat.cast_ofNat, mul_mul_mul_comm]; norm_num1; rfl
   have J : t ≤ L := k.symm ▸ (one_mul t).symm.trans_le (by
    rw [← mul_assoc]; exact w5_V2 (one_le_mul_of_one_le_of_one_le
     (by norm_num1) (Nat.one_le_cast.mpr (le_trans (w5_z rfl) R9))) tp.le)
   have L0 := w5_P d.1.2 tp J (k.symm ▸ (w5_V1 Z (w5_7a 6999).le).trans
    (by norm_num1)) j (d.1.2 v.1 v.2) (A := A.image Subtype.val)
    (fun _ hw => let ⟨z, _, e⟩ := mem_image.mp hw; e ▸ z.2) fun _ hw =>
     let ⟨z, E, e⟩ := mem_image.mp hw; e ▸ w5_L (mul_nonneg (w5_7a 499).le tp.le) l (hA z E)
   rw [card_image_of_injective _ Subtype.coe_injective,
    show L / t = 7000 * R from (div_eq_iff tp.ne').mpr (by rw [k, mul_assoc])] at L0
   refine Nat.cast_le (α := ℝ).mp (L0.trans ?_); rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, mul_pow, ← mul_assoc]
   exact w5_V2 (by norm_num1) (sq_nonneg (R : ℝ)))
   (by rwa [Fintype.card_coe, d.1.1])
  let m : ℝ := 1 / 10 ^ 379; let gb (v : S) := univ.filter (w5_g G v R')
  have pa (v : S) (Q : v ∈ C) : m * (n / (K' : ℝ) ^ 3) ≤
    ∑ z ∈ gb v, ∑ y ∈ univ.filter (G.Adj z), (‖z.1 - y.1‖ / o5 - 1) ^ 2 := by
   obtain ⟨i, T, U, fs⟩ := w5_W P (X v Q) (le_trans (w5_z rfl) R9)
   have inj := w5_I d.1.2 mp tp O fh' l j P W (le_trans (w5_z rfl) R1) RR
    ((mul_left_comm (R : ℝ) 500 t).trans_le
     ((w5_V1 Z (w5_7a 499).le).trans (by norm_num1)))
    (fun u c => X v Q _ (w5_m (c.trans (Nat.le_mul_of_pos_left R (w5_z rfl))) (T u c)))
    fun u h => fs u (le_of_lt h)
   let q (u : ℤ × ℤ) := (i u).1
   refine lo.trans ((discrete_gauss_theorema_egregium P4 (by norm_num1) MR Ms
    ⟨fun u _ => d.1.2 _ (i u).2, fun u c v _ w _ ht => by
     obtain ⟨s, he⟩ := w5_T (fs u ((w5_u.mp c).trans rR)) ht; obtain ⟨pf, V⟩ := W _ _ s
     exact lt_of_lt_of_le (mul_pos (w5_i 33) (sq_pos_of_pos tp))
      (w5_V d.1.2 mp tp O j (show IsPosFacet S (q u) (q v) (q w) pf by
        dsimp only [q]; rw [← he]; exact V) (fh' _ V.1))⟩
    fun u c v _ h => (l _ _ (U u v ((w5_u.mp c).trans rR) h)).trans
     ((by rw [← mul_assoc]; norm_num1; rfl : (500 : ℝ) * t = 500 / 3 * (3 * t)).trans_le ((w5_V1 L2
      (div_nonneg (w5_7a 499).le (w5_7a 2).le)).trans (w5_V2 (by norm_num1) P4.le)))).trans ?_)
   let F (x y : S) := (‖x.1 - y.1‖ / o5 - 1) ^ 2
   have S1 : hexStrainEnergy R' o5 q ≤ ∑ u ∈ hexBall R', ∑ w ∈ (hexBall R').filter (HexAdj u),
     F (i u) (i w) := (w5_V1 (sum_le_sum fun u _ => by
    rw [sum_filter]; exact sum_le_sum fun w _ => by
     by_cases h : HexAdj u w <;> [rw [if_pos h]; rw [if_neg h]]
     · split_ifs <;> first | exact le_rfl | exact sq_nonneg _
     · split_ifs with _ g; exacts [(h g).elim, le_rfl, le_rfl]) one_half_pos.le).trans
    (mul_le_of_le_one_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by norm_num1))
   refine S1.trans (le_trans (b := ∑ u ∈ hexBall R', ∑ y ∈ univ.filter (G.Adj (i u)), F (i u) y)
    (sum_le_sum fun u c => ?_) ?_)
   · rw [← sum_image (f := F (i u))
      fun a s b I e => inj (mem_filter.mp s).1 (mem_filter.mp I).1 e]
     exact sum_le_sum_of_subset_of_nonneg (fun _ hy => let ⟨w, hw, e⟩ := mem_image.mp hy
      e ▸ mem_filter.mpr ⟨mem_univ _, U u w ((w5_u.mp c).trans rR) (mem_filter.mp hw).2⟩)
      fun _ _ _ => sq_nonneg _
   · rw [← sum_image (f := fun z => ∑ y ∈ univ.filter (G.Adj z), F z y) inj]
     exact sum_le_sum_of_subset_of_nonneg (fun _ E => let ⟨u, c, e⟩ := mem_image.mp E
      e ▸ mem_filter.mpr ⟨mem_univ _, w5_m (w5_u.mp c) (T u ((w5_u.mp c).trans rR))⟩)
      fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have Kp : (0 : ℝ) < K' := Nat.cast_pos.mpr (le_max_left 1 K)
  have tt : m * (n / (K' : ℝ) ^ 2) ≤
    ∑ u : S, ∑ y ∈ univ.filter (G.Adj u), (‖u.1 - y.1‖ / o5 - 1) ^ 2 := by
   rw [show m * (n / (K' : ℝ) ^ 2) = ∑ _v ∈ C, m * (n / (K' : ℝ) ^ 3) by
    rw [sum_const, cc, nsmul_eq_mul, ← mul_assoc, mul_comm (K' : ℝ), mul_assoc]; congr 1
    exact ((div_eq_div_iff (pow_ne_zero 2 Kp.ne') (pow_ne_zero 3 Kp.ne')).mpr
     (by rw [pow_succ' (K' : ℝ) 2, ← mul_assoc, mul_comm (n : ℝ)])).trans
     (mul_div_assoc' (K' : ℝ) n _).symm]
   exact (sum_le_sum pa).trans ((sum_biUnion fun _ h1 _ h2 ne => disjoint_left.mpr fun z a b =>
    cd _ h1 _ h2 ne z (mem_filter.mp a).2 (mem_filter.mp b).2).symm.trans_le
    (sum_le_univ_sum_of_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _))
  have N : o / (n : ℝ) ^ 2 * (m * (n / (K' : ℝ) ^ 2)) = o / 10 ^ 379 / (n * K' ^ 2) := by
   rw [div_eq_mul_one_div o ((10 : ℝ) ^ 379), show (1 / 10 ^ 379 : ℝ) = m from rfl, eq_comm,
    div_eq_iff (mul_ne_zero r.ne' (pow_ne_zero 2 Kp.ne'))]; generalize (m : ℝ) = z
   rw [show o / (n : ℝ) ^ 2 * (z * (n / K' ^ 2)) * (n * K' ^ 2) =
    o * z * (n ^ 2 / n ^ 2) * (K' ^ 2 / K' ^ 2) by ring1,
    div_self (pow_ne_zero 2 r.ne'), div_self (pow_ne_zero 2 Kp.ne'), mul_one, mul_one]
  (sub_le_sub_right (add_le_add_right ((N.symm.trans_le
   (w5_V1 tt (div_nonneg Y.le (sq_nonneg (n : ℝ))))).trans_eq
   (congrArg _ (sum_congr rfl fun u _ => sum_congr (ext fun _ =>
    ⟨fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩,
     fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩⟩) fun _ _ => rfl))) _) _).trans
   (co n n4 S d))⟩
private lemma w5_9 : ∃ c : ℝ, ∃ N₀ : ℕ, 0 < c ∧ 4 ≤ N₀ ∧ ∀ n, N₀ ≤ n → ∀ S,
  IsMaxVolumeInscribed n S → c * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ nonHexDefectCount (oneSkeleton S) :=
 let ⟨b, t, o⟩ := exists_inscribed_volumeDeficit_upper_bound
 let ⟨f, a, s, k, e, m, df⟩ := w5_7; have c3 := add_pos t e
 let j9 := sqrt (f / (b + a)); let c := min 1 j9
 have h : 0 < c := lt_min one_pos (sqrt_pos.mpr (div_pos k c3))
 ⟨c, max s ⌈(2 / c) ^ 6⌉₊, h, m.trans (le_max_left ..), fun n g S i => le_of_not_gt fun l =>
   have n4 := m.trans ((le_max_left ..).trans g); let ⟨T, hT, tu⟩ := o n n4
   have d : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (w5_z rfl) n4)
   have rp := rpow_nonneg d.le ((1 : ℝ) / 6); have N3 := rpow_pos_of_pos d ((4 : ℝ) / 3)
   let K := nonHexDefectCount (oneSkeleton S); let K' : ℝ := ((max 1 K : ℕ) : ℝ)
   have kp : 0 < K' := Nat.cast_pos.mpr (le_max_left 1 K)
   have lo := df n ((le_max_left ..).trans g) S i
    (l.le.trans ((w5_V2 (min_le_left ..) rp).trans_eq (one_mul _)))
   have u : volumeDeficit S ≤ fejesTothConstant / n + b / (n : ℝ) ^ ((4 : ℝ) / 3) :=
    (sub_le_sub_left (i.2 T hT) _).trans tu
   have p : a / (n : ℝ) ^ 2 ≤ a / (n : ℝ) ^ ((4 : ℝ) / 3) :=
    div_le_div_of_nonneg_left e.le N3 ((rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr (le_trans (w5_z rfl) n4))
    (by norm_num1 : (4 : ℝ) / 3 ≤ (2 : ℕ))).trans_eq (rpow_natCast (n : ℝ) 2))
   have r : K' < j9 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have hm := w5_V2 (min_le_right 1 j9) rp; dsimp only [K']; rw [Nat.cast_max, Nat.cast_one]
    exact max_lt (by linarith only [w5_J zero_le_two h ((le_max_right ..).trans g), hm])
     (l.trans_le hm)
   have q : K' ^ 2 < f / (b + a) * (n : ℝ) ^ ((1 : ℝ) / 3) :=
    (pow_lt_pow_left₀ r kp.le two_ne_zero).trans_eq (by
     rw [mul_pow, sq_sqrt (div_pos k c3).le, ← rpow_natCast, ← rpow_mul d.le,
      show (1 : ℝ) / 6 * (2 : ℕ) = 1 / 3 by norm_num1])
   have j : (b + a) / (n : ℝ) ^ ((4 : ℝ) / 3) < f / (n * K' ^ 2) := by
    rw [div_lt_div_iff₀ N3 (mul_pos d (sq_pos_of_pos kp)), ← mul_assoc]
    refine (mul_lt_mul_of_pos_left q (mul_pos c3 d)).trans_eq ?_
    rw [show (b + a) * (n : ℝ) * (f / (b + a) * (n : ℝ) ^ ((1 : ℝ) / 3)) =
     (b + a) * (f / (b + a)) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) by
      rw [rpow_one]; ring1, mul_div_cancel₀ _ c3.ne', ← rpow_add d,
     show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num1]
   by rw [add_div] at j; linarith only [lo, u, p, j]⟩
private lemma w5_s2 : ∃ a b : ℝ, ∃ N₀ : ℕ, 0 < a ∧ 0 < b ∧ 4 ≤ N₀ ∧ ∀ n, N₀ ≤ n → ∀ S,
  IsMaxVolumeInscribed n S → a * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ lowValenceDefectCount (oneSkeleton S) ∧
   b * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ highValenceDefectCount (oneSkeleton S) := by classical exact
 let ⟨w, D, _, z⟩ := maxVolumeInscribed_delone_and_bounded_degree
 let ⟨c, v, y, q, lo⟩ := w5_9; let a := c / 8; have i : 0 < a := div_pos y (w5_7a 7)
 have dp : (0 : ℝ) < D + 7 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg D) (w5_7a 6)
 let b := a / (2 * (D + 7))
 ⟨a, b, max (max w v) ⌈(24 / a) ^ 6⌉₊, i, div_pos i (mul_pos two_pos dp),
  q.trans ((le_max_right ..).trans (le_max_left ..)), fun n m S j =>
  have n00 := (le_max_left ..).trans m
  have dg := (z n ((le_max_left ..).trans n00) S j).2.2.2.2.2
  have eu := (maxVolumeInscribed_oneSkeleton_planarTriangulation n
   (q.trans ((le_max_right ..).trans n00)) S j).2.choose_spec.2.2
  let G := oneSkeleton S; let FL := univ.filter fun u : S => vertexDegree G u ≤ 5
  let FH := univ.filter fun u : S => 7 ≤ vertexDegree G u
  have e : nonHexDefectCount G = FL.card + FH.card := by
   rw [nonHexDefectCount, w5_Z, show (univ.filter fun u : S => vertexDegree G u ≠ 6) = FL ∪ FH from
    ext fun u => by rw [mem_union, mem_filter, mem_filter, mem_filter]; exact
     ⟨fun ⟨t, h⟩ => ((lt_or_gt_of_ne h).imp Nat.le_of_lt_succ id).imp (⟨t, ·⟩) (⟨t, ·⟩),
      fun h => h.elim (fun ⟨t, l⟩ => ⟨t, ne_of_lt (Nat.lt_succ_of_le l)⟩)
       fun ⟨t, g⟩ => ⟨t, (Nat.lt_of_succ_le g).ne'⟩⟩,
    card_union_of_disjoint (disjoint_left.mpr fun u h1 d =>
     not_le_of_gt (Nat.lt_of_lt_of_le (w5_z rfl) (mem_filter.mp d).2) (mem_filter.mp h1).2)]
  have p : 12 + ∑ u ∈ FH, (vertexDegree G u - 6) = ∑ u ∈ FL, (6 - vertexDegree G u) := by
   have s (k) : k + (if k ≤ 5 then 6 - k else 0) = 6 + if 7 ≤ k then k - 6 else 0 := by
    by_cases h1 : k ≤ 5
    · rw [if_pos h1, if_neg (not_le_of_gt (lt_of_le_of_lt h1 (w5_z rfl))), add_zero,
       Nat.add_sub_of_le (le_trans h1 (w5_z rfl))]
    · rw [if_neg h1, add_zero]; by_cases d : 7 ≤ k
      · rw [if_pos d, Nat.add_sub_of_le (le_trans (w5_z rfl) d)]
      · rw [if_neg d]; exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge d)) (lt_of_not_ge h1)
   have hs := sum_congr (s₁ := univ) rfl fun u _ => s (vertexDegree G u)
   rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, card_univ,
    smul_eq_mul, mul_comm (Fintype.card S) 6, ← eu, add_assoc] at hs
   exact (Nat.add_left_cancel hs).symm
  have o {A : Finset S} {f : S → ℕ} (h : ∀ u ∈ A, 1 ≤ f u) : A.card ≤ ∑ u ∈ A, f u :=
   (mul_one _).symm.trans_le (card_nsmul_le_sum A f 1 h)
  have x : (FH.card : ℝ) ≤ FL.card * 6 := (Nat.cast_le.mpr (((o fun _ h => Nat.sub_pos_of_lt
   (Nat.lt_of_succ_le (mem_filter.mp h).2)).trans (Nat.le_add_left ..)).trans (p.trans_le
    (sum_le_card_nsmul FL _ 6 fun _ _ => Nat.sub_le ..)))).trans_eq
     (by rw [smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat])
  have g : a * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ FL.card := by
   have hK := lo n ((le_max_right ..).trans n00) S j; rw [e, Nat.cast_add] at hK
   dsimp only [a]; linarith only [hK, x]
  have r : (FL.card : ℝ) ≤ 12 + FH.card * (D + 7 : ℝ) := (Nat.cast_le.mpr ((o fun _ h =>
   Nat.sub_pos_of_lt (Nat.lt_succ_of_le (mem_filter.mp h).2)).trans (p ▸ Nat.add_le_add_left
    (((sum_le_card_nsmul FH _ D fun u _ =>
     (Nat.sub_le ..).trans (dg u)).trans_eq (smul_eq_mul ..)).trans
     (Nat.mul_le_mul_left _ (Nat.le_add_right D 7))) 12))).trans_eq
      (by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_ofNat])
  by
  unfold lowValenceDefectCount highValenceDefectCount; rw [w5_Z, w5_Z]; refine ⟨g, ?_⟩
  rw [show b * (n : ℝ) ^ ((1 : ℝ) / 6) = a / 2 * (n : ℝ) ^ ((1 : ℝ) / 6) / (D + 7) by
   dsimp only [b]; rw [div_mul_eq_div_div, div_mul_eq_mul_div], div_le_iff₀ dp]
  linarith only [g, w5_J (w5_7a 23).le i ((le_max_right ..).trans m), r]⟩
end w5_s

/-- Defect-controlled elastic volume-deficit lower bound for maximum-volume inscribed `n`-vertex
polyhedra: whenever the total non-hexagonal defect count `K` is at most `c_0 * n^(1/6)`, the
volume deficit exceeds `fejesTothConstant / n` by at least `c_el / (n * max(1, K)^2) - C_rem / n^2`,
driven by discrete Gauss curvature strain on `max(1, K)` disjoint defect-free hexagonal patches. -/
theorem maxVolumeInscribed_defect_energy_lower_bound :
    ∃ c₀ c_el C_rem : ℝ, ∃ N₀ : ℕ,
      0 < c₀ ∧ 0 < c_el ∧ 0 < C_rem ∧ 4 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        IsMaxVolumeInscribed n S →
        (nonHexDefectCount (oneSkeleton S) : ℝ) ≤ c₀ * (n : ℝ) ^ ((1 : ℝ) / 6) →
        fejesTothConstant / (n : ℝ) +
          c_el / ((n : ℝ) * ((max 1 (nonHexDefectCount (oneSkeleton S)) : ℕ) : ℝ) ^ 2) -
          C_rem / (n : ℝ) ^ 2 ≤ volumeDeficit S :=
 let ⟨ce, Cr, N₀, h1, h2, h3, h⟩ := w5_7
 ⟨1, ce, Cr, N₀, one_pos, h1, h2, h3, fun n hn S hS hk => h n hn S hS (by rwa [one_mul] at hk)⟩

/-- Quantitative Bowick-Nelson-Travesset defect-scar lower bound: the 1-skeleton of every
maximum-volume inscribed `n`-vertex polyhedron (`n >= N_0`) has at least `c * n^(1/6)` vertices
of degree different from `6`. -/
theorem maxVolumeInscribed_nonHexDefect_lower_bound :
    ∃ c : ℝ, ∃ N₀ : ℕ, 0 < c ∧ 4 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        IsMaxVolumeInscribed n S →
        c * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ (nonHexDefectCount (oneSkeleton S) : ℝ) := w5_9

/-- Two-sided Bowick-Nelson-Travesset defect-scar bounds: for all sufficiently large `n`, every
maximum-volume inscribed `n`-vertex polyhedron simultaneously contains at least `c_low * n^(1/6)`
vertices of valence `<= 5` and at least `c_high * n^(1/6)` vertices of valence `>= 7`. -/
theorem maxVolumeInscribed_two_sided_defect_scars :
    ∃ c_low c_high : ℝ, ∃ N₀ : ℕ, 0 < c_low ∧ 0 < c_high ∧ 4 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        IsMaxVolumeInscribed n S →
        c_low * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ (lowValenceDefectCount (oneSkeleton S) : ℝ) ∧
        c_high * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ (highValenceDefectCount (oneSkeleton S) : ℝ) := w5_s2

/-- Disproof of the Goldberg-Grace-Berman-Hanes mediality conjecture (OEIS A081621): for every
sufficiently large `n`, no maximum-volume `n`-vertex polyhedron inscribed in the unit sphere has
a medial `1`-skeleton triangulation. -/
theorem eventually_not_isMedialTriangulation_maxVolumeInscribed :
    ∃ N₀ : ℕ, 14 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        IsMaxVolumeInscribed n S → ¬ IsMedialTriangulation (oneSkeleton S) := by
 classical
 obtain ⟨_, ch, N₁, -, hch, -, hsc⟩ := maxVolumeInscribed_two_sided_defect_scars
 refine ⟨max (max 14 N₁) ⌈(1 / ch) ^ 6⌉₊, (le_max_left ..).trans (le_max_left ..),
  fun n hn S hS hm => ?_⟩
 have h1 := (w5_J zero_le_one hch ((le_max_right ..).trans hn)).trans
  (hsc n ((le_max_right ..).trans ((le_max_left ..).trans hn)) S hS).2
 have hp : 0 < highValenceDefectCount (oneSkeleton S) :=
  Nat.cast_pos (α := ℝ).mp (lt_of_lt_of_le zero_lt_one h1)
 rw [highValenceDefectCount, w5_Z] at hp
 obtain ⟨u, hu⟩ := Finset.card_pos.mp hp
 have h14 : 14 ≤ n := ((le_max_left ..).trans (le_max_left ..)).trans hn
 have hu7 := (Finset.mem_filter.mp hu).2
 rcases ((isMedialTriangulation_iff_five_six (oneSkeleton S)
  (Or.inr (by rw [Fintype.card_coe, hS.1.1]; exact h14))).mp hm).2 u with e | e <;>
  exact Nat.not_le_of_gt (w5_z rfl) (e ▸ hu7)

/-- Strong asymptotic disproof of Hugo Pfoertner's OEIS A339546 conjecture: for every sufficiently
large `n`, no maximum-volume `n`-vertex polyhedron inscribed in the unit sphere satisfies the
extremal minimum-valence property `HasExtremalMinValence`. -/
theorem eventually_not_hasExtremalMinValence_maxVolumeInscribed :
    ∃ N₀ : ℕ, 14 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        IsMaxVolumeInscribed n S → ¬ HasExtremalMinValence (oneSkeleton S) :=
 let ⟨N₀, hN, hn⟩ := eventually_not_isMedialTriangulation_maxVolumeInscribed
 ⟨N₀, hN, fun n h S hS he => hn n h S hS <| (hasExtremalMinValence_iff_isMedial _
  (Or.inr (by rw [Fintype.card_coe, hS.1.1]; exact hN.trans h))).mp he⟩

/-- Refutation of Hugo Pfoertner's universal OEIS A339546 conjecture on the minimum-valence
extremality of maximum-volume inscribed polyhedra. -/
theorem not_forall_maxVolumeInscribed_hasExtremalMinValence :
    ¬ (∀ n : ℕ, 4 ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 3)),
        IsMaxVolumeInscribed n S → HasExtremalMinValence (oneSkeleton S)) := fun h =>
  let ⟨N₀, hN, hn⟩ := eventually_not_hasExtremalMinValence_maxVolumeInscribed
  have h4 := le_trans (w5_z rfl) hN
  let ⟨S, hS, _⟩ := exists_maxVolumeInscribed N₀ h4; hn N₀ le_rfl S hS (h N₀ h4 S hS)
end OeisA339546

end
