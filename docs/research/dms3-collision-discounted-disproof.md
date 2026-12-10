# Nair–El Gamal inner bound for three receivers

## Result

Mergen's 2026 preprint gives an explicit counterexample to the universal
tightness of Nair and El Gamal's Proposition 5. The memoryless channel has
input $X\in\{0,1,2\}$. Receiver 1 sees $X$ with probability $15/16$ and an
erasure otherwise. Receivers 2 and 3 see $\mathbf{1}\{X=2\}$ and
$\mathbf{1}\{X=1\}$, respectively. All receivers decode the common message
and receiver 1 also decodes the independent private message. The point
$(R_0,R_1)=(0.2545,1.2144)$ is achievable in bits per channel use with
vanishing average probability that any receiver errs. On this channel,
the closed arXiv v2 and journal Proposition 5 regions both satisfy
$\tfrac43R_0+R_1\le 1.55325$ over all finite auxiliary alphabet sizes.
The achievable point exceeds that threshold by $29/60000$ bits per use.
The proof sharpens the error analysis of constant-composition Marton
binning by counting how often a wrong bin reuses the transmitted satellite
codeword.
[Mergen, Theorem 1 and channel model](https://github.com/gokhanmergen/agentic-information-theory/blob/9ccdd654b096ee8e245964f1b67731eaf3e7b42b/paper/dms3-collision-discounted-disproof/main.tex#L267-L351)

## Prior work

- Nair and El Gamal's original example improves on the straightforward
  extension of the Körner–Marton region. Their Proposition 5 gives a stronger
  general inner bound, with rate transfer added in the journal version.
  [Nair–El Gamal, arXiv v2, Eq. (14)](https://arxiv.org/html/0712.3327v2#S5.SS1)
  [Nair–El Gamal, IEEE 2009, Eq. (18)](https://www.mit.edu/~medard/Itpaperaward/The%20Capacity%20Region.pdf#page=8)
- Nair and Yazdanpanah's ISIT 2017 paper separates one-letter superposition
  coding from capacity when **two** receivers also decode the private
  message. Huang, Liu, and Liu's 2026 Marton separation concerns a
  two-receiver private-message problem.
  [Nair–Yazdanpanah, pp. 1038–1042](https://chandra.ie.cuhk.edu.hk/pub/papers/BC/3rec-dm.pdf)
  [Huang–Liu–Liu, Theorem 5](https://arxiv.org/abs/2608.19869)
- Saeedi Bidokhti, Prabhakaran, and Diggavi give a general block-Markov inner
  region and leave strict improvement open. Salman and Varanasi's example
  with the same message assignment compares a narrower superposition
  scheme with the capacity region of a combination network for particular
  choices of auxiliaries. The comparison of Mergen's witness with these two
  general regions and Romero and Varanasi's groupcasting region remains open
  in the preprint.
  [Saeedi Bidokhti et al., Section VII](https://arxiv.org/pdf/1411.2417)
  [Salman–Varanasi, Example 10](https://arxiv.org/pdf/1812.10525#page=28)
  [Romero–Varanasi](https://arxiv.org/abs/2011.04745)
  [Mergen, open problems](https://github.com/gokhanmergen/agentic-information-theory/blob/9ccdd654b096ee8e245964f1b67731eaf3e7b42b/paper/dms3-collision-discounted-disproof/main.tex#L1050-L1072)

## Atlas fit

The three-receiver problem merits a new open capacity-region entry. Record
the separation as progress and the achievable point as a lower bound for
the stated erasure–Blackwell channel. Its exact capacity region remains open.
[Mergen, discussion](https://github.com/gokhanmergen/agentic-information-theory/blob/9ccdd654b096ee8e245964f1b67731eaf3e7b42b/paper/dms3-collision-discounted-disproof/main.tex#L1037-L1064)

The nearest Atlas entries cover two independent private messages or a single
common message.
[General two-receiver broadcast](../../data/problems/general-two-receiver-broadcast-channel.yaml)
[Blackwell broadcast](../../data/problems/blackwell-broadcast-channel.yaml)
[Finite common-message broadcast](../../data/problems/finite-common-message-broadcast-channel.yaml)

The preprint and the project's review report Lean verification. For the
journal region use `InfoTheory.PaperProofs.Dms3PublishedRegion.capacity_ne_published`.
The frozen `disproof` theorem uses the arXiv v2 inequality list. This
assessment inspected the source declarations and relies on the upstream
kernel replay report. An Atlas proof record requires matching its
canonical claim to the relevant external declaration.
[Journal disproof](https://github.com/gokhanmergen/agentic-information-theory/blob/9ccdd654b096ee8e245964f1b67731eaf3e7b42b/lean/InfoTheory/PaperProofs/Dms3PublishedRegion.lean#L92-L131)
[Preprint disproof](https://github.com/gokhanmergen/agentic-information-theory/blob/9ccdd654b096ee8e245964f1b67731eaf3e7b42b/lean/InfoTheory/Solutions/DegradedMessageSetsBcThreeReceivers.lean#L23-L39)
[Upstream review](https://github.com/gokhanmergen/agentic-information-theory/blob/9ccdd654b096ee8e245964f1b67731eaf3e7b42b/paper/dms3-collision-discounted-disproof/REVIEW.md)
