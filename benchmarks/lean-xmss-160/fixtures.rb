# Extract the pinned Solidity fixtures. Encode the three dynamic ABI tails
# once for both Tarn and Forge, keeping upstream's expected booleans.
source = File.read('.upstream/evm/test/LeanXmss.t.sol')
first = source[/function pythonKey0_0.*?\}/m]
cases = [['key0_0', first, true]]
source.scan(/function test_python_(\w+)\(\).*?\{(.*?)\}/m) do |name, body|
  next if name == 'key0_0'
  raise name unless body.include?('check(') || body.include?('refused(')
  cases << [name, body, body.include?('check(')]
end
raise 'unexpected vectors' unless cases.size == 33 && cases.count(&:last) == 6

def word(n)
  [format('%064x', n)].pack('H*')
end

manifest = File.read('Tarn.toml.in')
cases.each_with_index do |(name, body, expected), i|
  fields = body.scan(/hex"(\h+)"/).flatten.map { |h| [h].pack('H*') }
  raise name unless fields.map(&:size) == [40, 40, 2264]
  data = ['de8f50a1'].pack('H*') + [96, 192, 288].map { |off| word(off) }.join
  fields.each { |f| data << word(f.size) << f << "\0" * (-f.size % 32) }
  File.binwrite(".upstream/inputs/#{i}.bin", data)
  manifest << <<~TOML

    [[test]]
    name = "#{name}"
    calldata_file = ".upstream/inputs/#{i}.bin"
    returns = [#{expected ? 1 : 0}]
  TOML
end
File.write('Tarn.toml', manifest)
