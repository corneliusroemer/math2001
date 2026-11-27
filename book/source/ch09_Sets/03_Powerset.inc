.. _powerset:

The type of sets
----------------

Definition
~~~~~~~~~~

Let :math:`X` be a type.  The collection of all sets in :math:`X` can itself be
considered as a type.  This type is sometimes denoted :math:`\mathcal{P}(X)`. [#]_  For
example, :math:`\{3,4,5\}`, :math:`\{n:\mathbb{N}\mid 8<n\}`, and
:math:`\{k:\mathbb{N}\mid\exists \ a, a^2=k\}` are all sets of natural numbers, which
means they are all of type :math:`\mathcal{P}(\mathbb{N})`.

In Lean, for a type ``X``, the type of sets in ``X`` is denoted ``Set X``.  Lean
will confirm that the three objects described above all have type ``Set ℕ``:

.. code-block:: lean

   #check {3, 4, 5} -- `{3, 4, 5} : Set ℕ`
   #check {n : ℕ | 8 < n} -- `{n | 8 < n} : Set ℕ`
   #check {k : ℕ | ∃ a, a ^ 2 = k} -- `{k | ∃ a, a ^ 2 = k} : Set ℕ`

This operation can be iterated: you can have sets in the type of sets, and so on.

.. code-block:: lean

   #check {{3, 4}, {4, 5, 6}} -- `{{3, 4}, {4, 5, 6}} : Set (Set ℕ)`
   #check {s : Set ℕ | 3 ∈ s} -- `{s | 3 ∈ s} : Set (Set ℕ)`

Exercise: write down an object of type ``Set (Set (Set ℕ))``.

Example
~~~~~~~

.. admonition:: Problem

   Show that
   :math:`\{n:\mathbb{N}\mid n\text{ is even}\}\notin\{s:\mathcal{P}(\mathbb{N})\mid 3 \in s\}`.

.. admonition:: Solution

   We must show 3 is not even.  It suffices to show that 3 is odd.  Indeed, :math:`3=2\cdot 1+1`.

.. code-block:: lean

   example : {n : ℕ | Nat.Even n} ∉ {s : Set ℕ | 3 ∈ s} := by
     dsimp
     rw [← Nat.odd_iff_not_even]
     use 1
     numbers

Example
~~~~~~~

Since :math:`\mathcal{P}(X)`, the type of sets in :math:`X`, is itself a type, we can consider
functions to and from it.

For example, given a set :math:`s` of natural numbers, we can build a new set
:math:`\{n:\mathbb{N}\mid n+1 \in s\}`.  Lean confirms that this operation (let us call it
:math:`p`) is a function from :math:`\mathcal{P}(\mathbb{N})` to :math:`\mathcal{P}(\mathbb{N})`.

.. code-block:: lean

   def p (s : Set ℕ) : Set ℕ := {n : ℕ | n + 1 ∈ s}

   #check @p -- `p : Set ℕ → Set ℕ`

.. admonition:: Problem

   Show that the function :math:`p` is not injective.

.. admonition:: Solution

   We must show that there exist sets :math:`s` and :math:`t`, such that
   (i) :math:`\{n:\mathbb{N}\mid n+1 \in s\} = \{n:\mathbb{N}\mid n+1 \in t\}`, and
   (ii) :math:`s \ne t`.

   Indeed, let us show that the sets :math:`\{0\}` and :math:`\emptyset` have this property.  We must
   show,
   (i) :math:`\{n:\mathbb{N}\mid n+1 = 0\} = \emptyset`, and
   (ii) :math:`\{0\} \ne \emptyset`.

   For the first statement, let :math:`x` be a natural number.  We must show that :math:`x+1 \ne 0`,
   which is true since :math:`x+1 > 0`.

   For the second statement, we must show that there exists a natural number :math:`k` such that
   :math:`k\in\{0\}` and :math:`k\notin\emptyset`, or vice versa.  Indeed, :math:`k=0` has this
   property.

.. code-block:: lean

   example : ¬ Injective p := by
     dsimp [Injective, p]
     push_neg
     use {0}, ∅
     dsimp
     constructor
     · ext x
       dsimp
       suffices x + 1 ≠ 0 by exhaust
       apply ne_of_gt
       extra
     · ext
       push_neg
       use 0
       dsimp
       exhaust

Example
~~~~~~~

.. admonition:: Problem

   Consider the function  :math:`q : \mathcal{P}(\mathbb{Z})\to \mathcal{P}(\mathbb{Z})` defined by,
   :math:`q(s)=\{n:\mathbb{Z}\mid n+1\in s\}`. Show that the function :math:`q` is injective.

.. admonition:: Solution

   We must show that for all sets :math:`s` and :math:`t`,
   if :math:`\{n:\mathbb{Z}\mid n+1 \in s\} = \{n:\mathbb{Z}\mid n+1 \in t\}`,
   then :math:`s = t`.

   Indeed, let :math:`s` and :math:`t` be sets and suppose that
   :math:`\{n:\mathbb{Z}\mid n+1 \in s\} = \{n:\mathbb{Z}\mid n+1 \in t\}`.

   Let :math:`k` be an integer.
   We must show that :math:`k\in s` if and only if :math:`k\in t`.
   Indeed, by the assumption,
   :math:`k -1\in\{n:\mathbb{Z}\mid n+1 \in s\}` if and only if :math:`k-1\in \{n:\mathbb{Z}\mid n+1 \in t\}`.
   Simplifying,
   :math:`k -1+1 \in s` if and only if :math:`k-1+1\in t`, and so
   :math:`k  \in s` if and only if :math:`k\in t`.

.. code-block:: lean

   def q (s : Set ℤ) : Set ℤ := {n : ℤ | n + 1 ∈ s}

   example : Injective q := by
     dsimp [Injective, q]
     intro s t hst
     ext k
     have hk : k - 1 ∈ {n | n + 1 ∈ s} ↔ k - 1 ∈ {n | n + 1 ∈ t} := by rw [hst]
     dsimp at hk
     conv at hk => ring
     apply hk

Example
~~~~~~~

.. admonition:: Problem

   Let :math:`X` be a type.  Prove that there does not exist a surjective function from  :math:`X` to
   :math:`\mathcal{P}(X)`.

.. admonition:: Solution

   Suppose for the sake of contradiction that some function :math:`f:X\to\mathcal{P}(X)` were
   surjective.  We introduce the
   following set in :math:`X`:

   .. math::

      s :=\{x:X\mid x\notin f(x)\}.

   Since :math:`f` is surjective, there exists some :math:`x` of type :math:`X` such that
   :math:`f(x)=s`. We consider cases according to whether :math:`x\in s`.

   **Case 1** (:math:`x\in s`):  Then by the definition of :math:`s`, it is true that
   :math:`x\notin f(x)`, so since :math:`f(x)=s`, we have :math:`x\notin s`, contradiction.

   **Case 2** (:math:`x\notin s`):  Then by the definition of :math:`s`, it is false that
   :math:`x\notin f(x)`, so since :math:`f(x)=s`, we have that it is false that :math:`x\notin s`,
   contradiction.

.. code-block:: lean

   example : ¬ ∃ f : X → Set X, Surjective f := by
     intro h
     obtain ⟨f, hf⟩ := h
     let s : Set X := {x | x ∉ f x}
     obtain ⟨x, hx⟩ := hf s
     by_cases hxs : x ∈ s
     · have hfx : x ∉ f x := hxs
       rw [hx] at hfx
       contradiction
     · have hfx : ¬ x ∉ f x := hxs
       rw [hx] at hfx
       contradiction

The idea behind this twisty proof is sometimes called the
`barber paradox <https://en.wikipedia.org/wiki/Barber_paradox>`_.  Here is the version featuring
barbers.  There is a town with a barber, and in this town, the barber shaves all men who don't shave
themselves.  Paradox: does the barber shave himself?

Exercises
~~~~~~~~~

1. Consider the function :math:`r : \mathcal{P}(\mathbb{N})\to \mathcal{P}(\mathbb{N})` defined by,
   :math:`r(s)=s\cup \{3\}`.  Show that :math:`r` is not injective.

   .. code-block:: lean

      def r (s : Set ℕ) : Set ℕ := s ∪ {3}

      example : ¬ Injective r := by
        sorry

2. Consider the sequence :math:`(U_n)` of sets of integers defined recursively by,

   .. math::

      U_0&=\mathbb{Z} \\
      \text{for }n:\mathbb{N},\quad U_{n+1} &=\{x:\mathbb{Z}\mid \exists \ y\in U_n, x = 2y \}.

   Show that for all natural numbers :math:`n`, :math:`U_n=\{x:\mathbb{Z}\mid 2^n\mid x\}`.

   .. code-block:: lean

      def U : ℕ → Set ℤ
        | 0 => univ
        | n + 1 => {x : ℤ | ∃ y ∈ U n, x = 2 * y}

      example (n : ℕ) : U n = {x : ℤ | (2:ℤ) ^ n ∣ x} := by
        simple_induction n with k hk
        · rw [U]
          sorry
        · rw [U]
          ext x
          dsimp
          sorry

.. rubric:: Footnotes

.. [#] In set theory, which we *don't* use as the logical foundation of this book,
   :math:`\mathcal{P}(X)` is referred to as
   the *power set* of :math:`X`.  Maybe in type theory we should refer to it as the "power type" of
   :math:`X` ...?
