.. _equivalence_relations:

Equivalence relations
---------------------

Example
~~~~~~~

.. admonition:: Definition

   A relation is an *equivalence relation*, if it is reflexive, symmetric and transitive.

.. admonition:: Problem

   Let :math:`n` be an integer.
   Show that the relation :math:`\sim` on :math:`\mathbb{Z}` defined by, :math:`x\sim y` if
   :math:`x\equiv y\mod n` is an equivalence relation.

.. admonition:: Solution

   By :numref:`Example %s <modeq_refl>`, the relation :math:`\sim`  is reflexive.

   By two of the exercises to :numref:`Section %s <theory_modular>`, the
   relation :math:`\sim`  is symmetric and transitive.

.. code-block:: lean

   variable (n : ℤ)

   local infix:50 "∼" => fun (x y : ℤ) ↦ x ≡ y [ZMOD n]

   example : Reflexive (· ∼ ·) := by
     dsimp [Reflexive]
     apply Int.ModEq.refl

   example : Symmetric (· ∼ ·) := by
     dsimp [Symmetric]
     apply Int.ModEq.symm

   example : Transitive (· ∼ ·) := by
     dsimp [Transitive]
     apply Int.ModEq.trans

Let's sketch (a portion of) this relation as a directed graph, say for :math:`n=3`.

.. figure:: /_static/mod3alt.png

It's a mess, but it's just possible to make out a pattern: the numbers form cliques, with, for
example, ... -5, -2, 1, 4, 7, ... all connected to each other and to nothing else.  We introduce
the following visual shorthand for such a directed graph: when nodes are given different colours,
this represents the directed graph in which all nodes of a given colour are connected
bi-directionally to all nodes of that colour (including themselves) and to no other nodes.

.. figure:: /_static/mod3.png

Example
~~~~~~~

.. admonition:: Problem

   Show that the relation :math:`\sim` on :math:`\mathbb{Z}` defined by :math:`a\sim b` if
   :math:`a^2=b^2` is an equivalence relation.

.. admonition:: Solution

   For all integers :math:`x`, we have :math:`x^2=x^2`, so :math:`x\sim x`.  Therefore the relation
   :math:`\sim` is reflexive.

   For all integers :math:`x` and :math:`y`, we have that if :math:`x\sim y` then :math:`x^2=y^2`,
   so :math:`y^2=x^2`, so :math:`y\sim x`.
   Therefore the relation :math:`\sim` is symmetric.

   For all integers :math:`x`, :math:`y` and :math:`z`, we have that if :math:`x\sim y` and
   :math:`y\sim z` then :math:`x^2=y^2` and :math:`y^2=z^2`, so

   .. math::

      x^2&=y^2\\
      &=z^2,

   so :math:`x\sim z`. Therefore the relation :math:`\sim` is transitive.

.. code-block:: lean

   local infix:50 "∼" => fun (x y : ℤ) ↦ x ^ 2 = y ^ 2

   example : Reflexive (· ∼ ·) := by
     dsimp [Reflexive]
     intro x
     ring

   example : Symmetric (· ∼ ·) := by
     dsimp [Symmetric]
     intro x y hxy
     rw [hxy]

   example : Transitive (· ∼ ·) := by
     dsimp [Transitive]
     intro x y z hxy hyz
     calc x ^ 2 = y ^ 2 := by rw [hxy]
       _ = z ^ 2 := by rw [hyz]

If you try to sketch the directed graph for this relation, you will see that it has the same
"clique" behaviour as the previous relation.  After sketching the directed graph, sketch the
multicoloured "clique" version.

Example
~~~~~~~

You have probably guessed that the colouring can be made consistent in this way for any equivalence
relation. Let's make this mathematically rigorous.

Let :math:`r` be an equivalence relation on a type :math:`\alpha`, denoted :math:`\sim` in infix notation.

.. admonition:: Definition

   For :math:`a` in :math:`\alpha`, the *equivalence class* of :math:`a` (denoted :math:`[a]`) is
   :math:`\{b:\alpha\mid a\sim b\}`.

.. admonition:: Theorem

   Since the relation :math:`r` is symmetric and transitive, for all :math:`a_1` and :math:`a_2`,
   if :math:`a_1\sim a_2`, then :math:`[a_1]=[a_2]`.

.. admonition:: Proof

   We must show that for all :math:`b` in :math:`\alpha`, :math:`a_1\sim b` if and only if
   :math:`a_2\sim b`.

   First, suppose that :math:`a_1\sim b`.  Since :math:`a_1\sim a_2`, by symmetry
   :math:`a_2\sim a_1`, and so by transitivity :math:`a_2\sim a_1\sim b`.

   Conversely, suppose that :math:`a_2\sim b`.  Then since :math:`a_1\sim a_2`, by transitivity
   :math:`a_1\sim a_2\sim b`.

.. code-block:: lean

   notation:arg "⦍" a "⦐" => { b | a ∼ b }

   theorem EquivalenceClass.eq_of_rel (h_symm : @Symmetric α r) (h_trans : @Transitive α r)
       {a1 a2 : α} (ha : a1 ∼ a2) :
       ⦍a1⦐ = ⦍a2⦐ := by
     ext b
     dsimp
     constructor
     · intro ha1b
       apply h_trans (y := a1)
       · apply h_symm ha
       · apply ha1b
     · intro ha2b
       apply h_trans ha ha2b

.. admonition:: Theorem

   Since the relation :math:`r` is reflexive, every :math:`a` is an element of its own equivalence
   class: :math:`a\in [a]`.

.. admonition:: Proof

   We must show that for all :math:`a`, it is true that :math:`a\sim a`, and this is the definition
   of reflexivity.

.. code-block:: lean

   theorem EquivalenceClass.mem_self (h_refl : @Reflexive α r) (a : α) :
       a ∈ { b : α | a ∼ b } := by
     dsimp
     apply h_refl

Example
~~~~~~~

Consider the relation :math:`=` on :math:`\mathbb{Z}`.  It is an equivalence relation, by
:numref:`Example %s <equals_relation>`.

Exercise: Sketch this relation, by drawing (a portion of) the underlying type
:math:`\mathbb{Z}` along a line, then colouring each equivalence class in a different colour.

Example
~~~~~~~

.. admonition:: Problem

   Show that the relation :math:`\sim` on :math:`\mathbb{Z}\times\mathbb{N}` defined by,
   :math:`(a,b)\sim(c,d)` if :math:`a(d+1)=c(b+1)`, is an equivalence relation.

.. admonition:: Solution

   For all :math:`(a,b)` in :math:`\mathbb{Z}\times\mathbb{N}`, :math:`a(b+1)=a(b+1)`, so
   :math:`(a,b)\sim (a,b)`.  Therefore :math:`\sim` is reflexive.

   For all :math:`(a,b)` and :math:`(c,d)` in :math:`\mathbb{Z}\times\mathbb{N}`, if
   :math:`(a,b)\sim (c,d)` then :math:`a(d+1)=c(b+1)`, so :math:`c(b+1)=a(d+1)`, so
   :math:`(c,d)\sim (a,b)`.  Therefore :math:`\sim` is symmetric.

   For all :math:`(a,b)`, :math:`(c,d)` and :math:`(e,f)` in :math:`\mathbb{Z}\times\mathbb{N}`, if
   :math:`(a,b)\sim (c,d)` and :math:`(c,d)\sim (e,f)` then :math:`a(d+1)=c(b+1)` and
   :math:`c(f+1)=e(d+1)`.  We will show that :math:`a(f+1)=e(b+1)`, which will imply that
   :math:`(a,b)\sim (e,f)`, which proves the transitivity of :math:`\sim`.

   Since :math:`d+1>0`, it suffices to prove that
   :math:`(d+1)\left[a(f+1)\right]=(d+1)\left[e(b+1)\right]`.  Let
   :math:`B:= b+1`, :math:`D:= d+1`, and :math:`F:= f+1`: then we know that :math:`aD=cB` and
   :math:`cF=eD` and need to prove that :math:`D(aF)=D(eB)`.

   Indeed,

   .. math::

      D  (a  F) &= (a  D)  F \\
        & = (c  B)  F \\
        & = (c  F)  B \\
        & = (e  D)  B \\
        & = D  (e  B).

.. code-block:: lean

   local infix:50 "∼" => fun ((a, b) : ℤ × ℕ) (c, d) ↦ a * (d + 1) = c * (b + 1)

   example : Reflexive (· ∼ ·) := by
     dsimp [Reflexive]
     intro (a, b)
     dsimp

   example : Symmetric (· ∼ ·) := by
     dsimp [Symmetric]
     intro (a, b) (c, d) h
     dsimp at *
     rw [h]

   example : Transitive (· ∼ ·) := by
     dsimp [Transitive]
     intro (a, b) (c, d) (e, f) h1 h2
     dsimp at *
     set B := (b:ℤ) + 1
     set D := (d:ℤ) + 1
     set F := (f:ℤ) + 1
     have :=
     calc D * (a * F) = (a * D) * F := by ring
       _ = (c * B) * F := by rw [h1]
       _ = (c * F) * B := by ring
       _ = (e * D) * B := by rw [h2]
       _ = D * (e * B) := by ring
     cancel D at this

Now, sketch the relation :math:`\sim`, by drawing (a portion of) the underlying type
:math:`\mathbb{Z}\times\mathbb{N}` in the plane, then colouring each equivalence class in a
different colour.

Example
~~~~~~~

.. admonition:: Theorem

   The relation :math:`\sim` on the type of level-0 types defined by,
   :math:`\alpha\sim\beta` if there exists a bijective function :math:`f:\alpha\to\beta`,
   is an equivalence relation.

.. code-block:: lean

   local infix:50 "∼" => fun (α β : Type) ↦ ∃ f : α → β, Bijective f

   example : Reflexive (· ∼ ·) := by
     dsimp [Reflexive]
     intro α
     use id
     rw [bijective_iff_exists_inverse]
     use id
     constructor
     · rfl
     · rfl

   example : Symmetric (· ∼ ·) := by
     dsimp [Symmetric]
     intro α β h
     obtain ⟨f, hf⟩ := h
     rw [bijective_iff_exists_inverse] at hf
     obtain ⟨g, hfg1, hfg2⟩ := hf
     use g
     rw [bijective_iff_exists_inverse]
     use f
     constructor
     · apply hfg2
     · apply hfg1

   example : Transitive (· ∼ ·) := by
     dsimp [Transitive]
     intro α β γ h1 h2
     obtain ⟨f1, hf1a, hf1b⟩ := h1
     obtain ⟨f2, hf2a, hf2b⟩ := h2
     use f2 ∘ f1
     constructor
     · apply Injective.comp
       · apply hf2a
       · apply hf1a
     · apply Surjective.comp
       · apply hf2b
       · apply hf1b

Exercises
~~~~~~~~~

1. Consider the relation :math:`\sim` on :math:`\mathbb{Z}` defined by, :math:`a\sim b` if there
   exist positive integers :math:`m` and :math:`n` such that
   :math:`am=bn`.

   * Show that :math:`\sim` is an equivalence relation.
   * Sketch the relation :math:`\sim`, by drawing (a portion of) the underlying type
     :math:`\mathbb{Z}` along a line, then
     colouring each equivalence class in a different colour.

   .. code-block:: lean

      local infix:50 "∼" => fun (a b : ℤ) ↦ ∃ m n, m > 0 ∧ n > 0 ∧ a * m = b * n

      example : Reflexive (· ∼ ·) := by
        sorry

      example : Symmetric (· ∼ ·) := by
        sorry

      example : Transitive (· ∼ ·) := by
        sorry

2. Consider the relation :math:`\sim` on :math:`\mathbb{N}^2` defined by, :math:`(a,b)\sim(c,d)` if
   :math:`a+d=b+c`.

   * Show that :math:`\sim` is an equivalence relation.
   * Sketch the relation :math:`\sim`, by drawing  (a portion of) the underlying type
     :math:`\mathbb{N}^2` in the plane, then
     colouring each equivalence class in a different colour.

   .. code-block:: lean

      local infix:50 "∼" => fun ((a, b) : ℕ × ℕ) (c, d) ↦ a + d = b + c

      example : Reflexive (· ∼ ·) := by
        sorry

      example : Symmetric (· ∼ ·) := by
        sorry

      example : Transitive (· ∼ ·) := by
        sorry

3. Consider the relation :math:`\sim` on :math:`\mathbb{Z}^2` defined by, :math:`(a,b)\sim(c,d)` if
   there exist positive integers :math:`m` and :math:`n` with :math:`mb(b^2-3a^2)=nd(d^2-3c^2)`.

   * Show that :math:`\sim` is an equivalence relation.
   * Sketch the relation :math:`\sim`, by drawing (a portion of) the underlying type
     :math:`\mathbb{Z}^2` in the plane, then
     colouring each equivalence class in a different colour.

   .. code-block:: lean

      local infix:50 "∼" => fun ((a, b) : ℤ × ℤ) (c, d) ↦
        ∃ m n, m > 0 ∧ n > 0 ∧ m * b * (b ^ 2 - 3 * a ^ 2) = n * d * (d ^ 2 - 3 * c ^ 2)

      example : Reflexive (· ∼ ·) := by
        sorry

      example : Symmetric (· ∼ ·) := by
        sorry

      example : Transitive (· ∼ ·) := by
        sorry
